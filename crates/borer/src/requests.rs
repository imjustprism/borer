//! Running one request off the transport's threads, a few at a time, under
//! the deadline it stops at.
//!
//! A tool or a resource read is synchronous engine work that can take
//! minutes, so it runs on a blocking thread, and at most
//! [`REQUESTS_MAX`] of them at once: more requests wait for a permit
//! instead of each taking a core and memory. Each runs with a
//! [`Cancel`] the gate raises when the request's deadline passes
//! (`BORER_DEADLINE_SECS`, [`DEADLINE_DEFAULT`] unless set, `0` for none);
//! the engine's long loops (the decompile pipeline, the emulators, the
//! sweeps over callers and decoders) then stop at their next check, and
//! the answer ends with [`Gate::note`] saying it is partial. The deadline
//! only decides whether an answer finishes, never what a finished one
//! says: every other cap is a count. The client's cancel
//! (`notifications/cancelled`) raises the same flag, and a request it
//! stops answers nothing: no partial text goes out as an answer.
//!
//! A flag only asks the work to stop, and work past its last check runs on
//! holding its permit, so the gate says so on stderr: when the deadline
//! passes or the client cancels while the work runs, at each doubling of
//! the time it runs on after ([`Report`]), and when it ends. The time is
//! counted in the timer's own sleeps, not read from a clock, and no line
//! goes into an answer.

use std::future::Future;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use borer_engine::cancel::Cancel;
use borer_front::deadline::{DEADLINE_DEFAULT, deadline_of, note};
use rmcp::ErrorData;
use tokio::sync::Semaphore;

use crate::errors::err_internal;

/// Most requests the engine works on at once.
const REQUESTS_MAX: usize = 2;

/// What a request the client cancelled answers, which rmcp drops.
const CALLED_OFF: &str = "the client cancelled the request, so it stopped and answers nothing";

/// How a request whose work runs on past its deadline or its cancel is
/// reported.
#[derive(Debug, Clone, Copy)]
struct Report {
    /// One count of the time the work runs on.
    tick: Duration,
    /// Ticks before the first line saying it still runs; each later line
    /// comes at twice the ticks of the one before.
    first: u32,
    /// Where each line goes.
    say: fn(&str),
}

impl Report {
    /// One line a second, the first a minute on, to stderr.
    const STDERR: Report = Report {
        tick: Duration::from_secs(1),
        first: 60,
        say: say_on_stderr,
    };

    /// Returns `ticks` of this report in whole seconds.
    ///
    /// # Arguments
    ///
    /// * `ticks` - Ticks counted.
    fn secs(self, ticks: u32) -> u64 {
        self.tick.saturating_mul(ticks).as_secs()
    }
}

/// Writes one line to stderr, through [`say_into`].
///
/// # Arguments
///
/// * `line` - The line, without its end.
fn say_on_stderr(line: &str) {
    say_into(&mut std::io::stderr().lock(), line);
}

/// Writes one line to `out`, never failing.
///
/// A write that fails (a client that closed its end of stderr) is given
/// up, since there is nowhere left to report it, and a diagnostic line must
/// never cost a request its answer, as `eprintln!` would by panicking.
///
/// # Arguments
///
/// * `out` - Where the line goes.
/// * `line` - The line, without its end.
fn say_into(out: &mut impl std::io::Write, line: &str) {
    writeln!(out, "{line}").unwrap_or_default();
}

/// Why a request's work runs on after its flag was raised.
#[derive(Debug, Clone, Copy)]
enum Overdue {
    /// Its deadline, this long, passed.
    Deadline(Duration),
    /// The client cancelled it.
    CalledOff,
}

impl Overdue {
    /// Returns what happened, as a line's predicate says it.
    fn began(self) -> String {
        match self {
            Overdue::Deadline(after) => format!("passed its deadline of {} s", after.as_secs()),
            Overdue::CalledOff => "was cancelled by the client".to_owned(),
        }
    }

    /// Returns what a time the work runs on is counted from.
    fn since(self) -> &'static str {
        match self {
            Overdue::Deadline(_) => "past its deadline",
            Overdue::CalledOff => "after the client cancelled it",
        }
    }
}

/// What the gate knows of one request whose work may run on, shared by its
/// timer, its watch and the request.
#[derive(Debug)]
struct Late {
    /// The request as its lines name it.
    name: String,
    /// Why it runs on, set once by whichever raised its flag first.
    why: OnceLock<Overdue>,
    /// Whether it is settled that the work ran on or did not: set by the
    /// work as it returns, or by the first [`Late::runs_on`] before it
    /// says anything, whichever comes first.
    settled: AtomicBool,
    /// Ticks counted since.
    ticks: AtomicU32,
    /// How it is reported.
    report: Report,
}

impl Late {
    /// Returns a record of a request whose work has not yet run on.
    ///
    /// # Arguments
    ///
    /// * `name` - The request as its lines name it, on one line.
    /// * `report` - How it is reported.
    fn new(name: String, report: Report) -> Self {
        Late {
            name,
            why: OnceLock::new(),
            settled: AtomicBool::new(false),
            ticks: AtomicU32::new(0),
            report,
        }
    }

    /// Settles that the work returned before anything said it ran on, so
    /// nothing will.
    fn finished(&self) {
        self.settled.store(true, Ordering::SeqCst);
    }

    /// Says the work runs on for `why`, then at each doubling of the time
    /// it runs on; returns at once when the work already returned
    /// ([`Late::finished`]) or it was said for another reason.
    ///
    /// The future never ends: the request aborts it when its work ends.
    ///
    /// # Arguments
    ///
    /// * `why` - Why the flag was raised.
    #[expect(
        clippy::infinite_loop,
        reason = "the request aborts the ticking when its work ends"
    )]
    async fn runs_on(&self, why: Overdue) {
        if self.settled.swap(true, Ordering::SeqCst) || self.why.set(why).is_err() {
            return;
        }
        let Late { name, report, .. } = self;
        (report.say)(&format!("borer: {name} {}; its work runs on", why.began()));
        let mut next = report.first;
        loop {
            tokio::time::sleep(report.tick).await;
            let ticks = self.ticks.fetch_add(1, Ordering::Relaxed).saturating_add(1);
            if ticks >= next {
                let secs = report.secs(ticks);
                (report.say)(&format!(
                    "borer: {name} still runs {secs} s {}",
                    why.since()
                ));
                next = next.saturating_mul(2);
            }
        }
    }

    /// Says the work ended, when it ran on.
    fn ended(&self) {
        if let Some(why) = self.why.get() {
            let secs = self.report.secs(self.ticks.load(Ordering::Relaxed));
            let name = &self.name;
            (self.report.say)(&format!("borer: {name} ended {secs} s {}", why.since()));
        }
    }
}

/// Says, when dropped holding a request, that the request was dropped with
/// its work still running.
///
/// The runtime drops every request as the session ends, and the work runs
/// on into the exit's grace.
struct Running<'l>(Option<&'l Late>);

impl Drop for Running<'_> {
    /// Says the request was dropped, unless its work returned first.
    fn drop(&mut self) {
        if let Some(late) = self.0 {
            let name = &late.name;
            (late.report.say)(&format!(
                "borer: {name} was dropped while its work still runs"
            ));
        }
    }
}

/// Returns a resource read as its stderr lines name it: the URI without its
/// `!` options. [`Gate::run`] cuts it to one line of at most
/// [`borer_engine::text::OUTSIDE_MAX`] characters.
///
/// # Arguments
///
/// * `uri` - The URI read.
pub(crate) fn uri_name(uri: &str) -> &str {
    uri.split('!').next().unwrap_or_default()
}

/// The permits requests run under, and the deadline each is given.
#[derive(Debug, Clone)]
pub(crate) struct Gate {
    /// One permit per request running.
    permits: Arc<Semaphore>,
    /// How long a request runs, `None` for no limit.
    deadline: Option<Duration>,
    /// How a request running on past its deadline or cancel is reported.
    report: Report,
}

impl Default for Gate {
    /// A gate with [`REQUESTS_MAX`] permits and [`DEADLINE_DEFAULT`].
    fn default() -> Self {
        Gate::with_deadline(Some(DEADLINE_DEFAULT))
    }
}

/// What a request answered, and whether its deadline cut it.
#[derive(Debug)]
pub(crate) struct Ran<R> {
    /// The request's own answer.
    pub(crate) answer: R,
    /// Whether the deadline passed while it ran, so its answer may be
    /// partial.
    pub(crate) cut: bool,
}

impl Gate {
    /// A gate whose requests are given `deadline`.
    ///
    /// # Arguments
    ///
    /// * `deadline` - How long a request runs, `None` for no limit.
    ///
    /// # Returns
    ///
    /// The gate, with [`REQUESTS_MAX`] permits.
    pub(crate) fn with_deadline(deadline: Option<Duration>) -> Self {
        Gate {
            permits: Arc::new(Semaphore::new(REQUESTS_MAX)),
            deadline,
            report: Report::STDERR,
        }
    }

    /// The gate the environment configures: `BORER_DEADLINE_SECS` seconds,
    /// `0` for no limit, [`DEADLINE_DEFAULT`] when it is unset or not a
    /// number (said on stderr).
    ///
    /// # Returns
    ///
    /// The gate.
    pub(crate) fn from_env() -> Self {
        match deadline_of(
            std::env::var(borer_front::deadline::DEADLINE_ENV)
                .ok()
                .as_deref(),
        ) {
            Ok(deadline) => Self::with_deadline(deadline),
            Err(why) => {
                eprintln!("borer: {why}");
                Self::default()
            }
        }
    }

    /// Says how a cut answer was cut, for its last line.
    ///
    /// # Returns
    ///
    /// The note, naming the deadline and the variable that sets it.
    pub(crate) fn note(&self) -> String {
        note(self.deadline)
    }

    /// Runs one request on a blocking thread once a permit is free, with
    /// its cancel flag raised when the deadline passes or the client
    /// cancels it; a request the client cancels while it waits for its
    /// permit never runs.
    ///
    /// When the work is still running as its flag is raised, stderr says
    /// so, then again at each doubling of the time it runs on, and once
    /// more when it ends ([`Report`]).
    ///
    /// # Arguments
    ///
    /// * `name` - The request as stderr names it, on one line: the tool's
    ///   name, or the URI read ([`uri_name`]).
    /// * `stop` - Ends when the client cancels the request (the request
    ///   context's token, `RequestContext::ct`).
    /// * `work` - The request.
    ///
    /// # Returns
    ///
    /// Its answer, and whether the deadline cut it.
    ///
    /// # Errors
    ///
    /// Internal error when the client cancelled the request, so its
    /// answer, whole or not, is dropped; when the permits are closed; or
    /// when the work panicked past every guard.
    pub(crate) async fn run<R: Send + 'static>(
        &self,
        name: &str,
        stop: impl Future<Output = ()> + Send + 'static,
        work: impl FnOnce() -> R + Send + 'static,
    ) -> Result<Ran<R>, ErrorData> {
        let mut stop = Box::pin(stop);
        let _permit = tokio::select! {
            biased;
            () = &mut stop => return Err(err_internal(CALLED_OFF)),
            permit = self.permits.acquire() => {
                permit.map_err(|e| err_internal(format!("the request queue closed: {e}")))?
            }
        };
        let cancel = Cancel::new();
        let late = Arc::new(Late::new(borer_engine::text::one_line(name), self.report));
        let timer = self.deadline.map(|after| {
            let (cancel, late) = (cancel.clone(), Arc::clone(&late));
            tokio::spawn(async move {
                tokio::time::sleep(after).await;
                cancel.raise();
                late.runs_on(Overdue::Deadline(after)).await;
            })
        });
        let called_off = Cancel::new();
        let watch = {
            let (cancel, called_off) = (cancel.clone(), called_off.clone());
            let late = Arc::clone(&late);
            tokio::spawn(async move {
                stop.await;
                called_off.raise();
                cancel.raise();
                late.runs_on(Overdue::CalledOff).await;
            })
        };
        let (flag, done) = (cancel.clone(), Arc::clone(&late));
        let mut running = Running(Some(&late));
        let answer = tokio::task::spawn_blocking(move || {
            let answer = flag.within(work);
            done.finished();
            answer
        })
        .await;
        running.0 = None;
        for task in timer.into_iter().chain([watch]) {
            task.abort();
            if let Err(e) = task.await
                && e.is_panic()
            {
                (late.report.say)(&format!("borer: the timer of {} faulted: {e}", late.name));
            }
        }
        late.ended();
        if called_off.is_raised() {
            return Err(err_internal(CALLED_OFF));
        }
        let answer = answer.map_err(|e| err_internal(format!("the request faulted: {e}")))?;
        Ok(Ran {
            answer,
            cut: cancel.is_raised(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Gate;
    use borer_engine::emulate::{Emulator, Limit, Stop};
    use borer_engine::program::{Arch, Program, Section};
    use std::time::Duration;

    /// A request past its deadline stops its emulation at the time limit
    /// and says it was cut; one within it is not.
    ///
    /// # Panics
    ///
    /// When the emulation runs to its budget past the deadline, or a quick
    /// request is said to be cut.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_past_its_deadline_stops_at_the_time_limit() {
        let text = Section::mapped(".text", 0x1000, 0, 2, false, true);
        let spin = || {
            let p = Program::raw(
                vec![0xeb, 0xfe],
                Arch::X86_64,
                0,
                Some(0x1000),
                vec![text.clone()],
            );
            move || {
                let mut emu = Emulator::new(&p, usize::MAX).expect("an emulator");
                emu.run(0x1000).stop
            }
        };
        let gate = Gate::with_deadline(Some(Duration::from_millis(50)));
        let ran = gate
            .run("t", std::future::pending(), spin())
            .await
            .expect("the request answers");
        assert_eq!(ran.answer, Stop::Limit(Limit::Time));
        assert_eq!(ran.answer.to_string(), "stopped: time limit");
        assert!(ran.cut);
        assert!(gate.note().starts_with("# stopped: time limit"));
        let quick = gate
            .run("t", std::future::pending(), || 7)
            .await
            .expect("the request answers");
        assert_eq!((quick.answer, quick.cut), (7, false));
    }

    /// A request the client cancels while it runs answers an error, not
    /// what it had so far.
    ///
    /// Its emulation stops at the check the deadline stops it at, though
    /// the gate gives it no deadline.
    ///
    /// # Panics
    ///
    /// When the cancelled request answers, or runs to its budget.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_the_client_cancels_stops_and_answers_nothing() {
        let text = Section::mapped(".text", 0x1000, 0, 2, false, true);
        let p = Program::raw(vec![0xeb, 0xfe], Arch::X86_64, 0, Some(0x1000), vec![text]);
        let (began, started) = tokio::sync::oneshot::channel();
        let (cancel, cancelled) = tokio::sync::oneshot::channel::<()>();
        let gate = Gate::with_deadline(None);
        let stop = async move {
            let _ = cancelled.await;
        };
        let ran = tokio::spawn(async move {
            gate.run("t", stop, move || {
                let mut emu = Emulator::new(&p, usize::MAX).expect("an emulator");
                let _ = began.send(());
                emu.run(0x1000).stop
            })
            .await
        });
        started.await.expect("the request starts");
        cancel.send(()).expect("the request waits");
        let refused = ran
            .await
            .expect("the request ends")
            .expect_err("a cancelled request answers nothing");
        assert!(refused.message.contains("client cancelled"), "{refused:?}");
    }

    /// A request the client cancels while it waits for a permit never
    /// runs, so a cancelled edit changes nothing.
    ///
    /// # Panics
    ///
    /// When the cancelled request runs or answers.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_cancelled_in_the_queue_never_runs() {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};
        let gate = Gate::with_deadline(None);
        let (free, freed) = tokio::sync::watch::channel(false);
        let busy: Vec<_> = (0..super::REQUESTS_MAX)
            .map(|_| {
                let (gate, mut freed) = (gate.clone(), freed.clone());
                tokio::spawn(async move {
                    gate.run("t", std::future::pending(), move || {
                        tokio::runtime::Handle::current()
                            .block_on(freed.wait_for(|f| *f))
                            .map(|_| ())
                    })
                    .await
                })
            })
            .collect();
        while gate.permits.available_permits() > 0 {
            tokio::task::yield_now().await;
        }
        let ran = Arc::new(AtomicBool::new(false));
        let edit = Arc::clone(&ran);
        let refused = gate
            .run("t", std::future::ready(()), move || {
                edit.store(true, Ordering::SeqCst);
            })
            .await
            .expect_err("a cancelled request answers nothing");
        assert!(refused.message.contains("client cancelled"), "{refused:?}");
        assert!(!ran.load(Ordering::SeqCst), "the cancelled request ran");
        free.send(true).expect("the busy requests wait");
        for request in busy {
            let done = request.await.expect("the busy request ends");
            assert!(done.is_ok_and(|r| r.answer.is_ok()));
        }
    }

    /// Returns a server holding one function at `0x1000`, `mov eax, 1; ret`.
    fn one_function() -> crate::BorerServer {
        server_of(vec![0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]) // ASM: mov eax, 1; ret
    }

    /// Returns a server holding `code` mapped at `0x1000`, its entry there.
    ///
    /// # Arguments
    ///
    /// * `code` - The bytes of `.text`.
    ///
    /// # Panics
    ///
    /// When `code` is longer than the address space.
    fn server_of(code: Vec<u8>) -> crate::BorerServer {
        let len = u64::try_from(code.len()).expect("a small image");
        let text = Section::mapped(".text", 0x1000, 0, len, false, true);
        let program = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
        crate::BorerServer {
            program: std::sync::Arc::new(std::sync::RwLock::new(Some(std::sync::Arc::new(
                program,
            )))),
            pdb_applied: std::sync::Arc::new(std::sync::RwLock::new(true)),
            ..crate::BorerServer::default()
        }
    }

    /// Reads whose deadline passes before they decompile answer promptly
    /// that the decompile stopped and end with the note, and leave nothing
    /// behind: the next read answers whole, as a fresh server does.
    ///
    /// The work waits for the gate's flag before it reads, so the deadline
    /// has passed whatever the machine's speed.
    ///
    /// # Panics
    ///
    /// When the cut answer lacks the stop or the note, or the next read
    /// differs from a fresh server's.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_read_past_its_deadline_says_it_stopped_and_keeps_nothing() {
        let server = one_function();
        let gate = Gate::with_deadline(Some(Duration::ZERO));
        let reader = server.clone();
        let ran = gate
            .run("t", std::future::pending(), move || {
                while !borer_engine::cancel::Cancel::raised() {
                    std::thread::yield_now();
                }
                ["function", "decompile"].map(|r| reader.read_uri(&format!("borer://{r}/0x1000")))
            })
            .await
            .expect("the request answers");
        assert!(ran.cut);
        let [summary, text] = ran.answer.map(|read| read.expect("the read answers").1);
        assert!(text.contains("// stopped: time limit"), "{text}");
        for cut in [summary, text] {
            assert!(
                cut.contains("# stopped: time limit: the request ran past"),
                "{cut}"
            );
        }
        let whole = server
            .resource_text("borer://function/0x1000")
            .expect("reads");
        assert!(!whole.contains("stopped"), "{whole}");
        assert_eq!(
            whole,
            one_function()
                .resource_text("borer://function/0x1000")
                .expect("reads")
        );
    }

    /// The lines [`report_into`] received.
    static SAID: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

    /// Keeps a line of the gate's report in [`SAID`].
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    ///
    /// # Panics
    ///
    /// When a writer panicked holding [`SAID`].
    fn report_into(line: &str) {
        SAID.lock().expect("one test writes").push(line.to_owned());
    }

    /// Returns the lines [`SAID`] holds about one request, in order.
    ///
    /// # Arguments
    ///
    /// * `name` - The request's name; each test names its own.
    ///
    /// # Panics
    ///
    /// When a writer panicked holding [`SAID`].
    fn said_of(name: &str) -> Vec<String> {
        let head = format!("borer: {name} ");
        let said = SAID.lock().expect("no writer panicked");
        said.iter()
            .filter(|l| l.starts_with(&head))
            .cloned()
            .collect()
    }

    /// A writer whose every write fails, as stderr does once the client
    /// closed its end.
    struct Refuses;

    impl std::io::Write for Refuses {
        /// Fails as a closed pipe does.
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::ErrorKind::BrokenPipe.into())
        }

        /// Fails as a closed pipe does.
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::ErrorKind::BrokenPipe.into())
        }
    }

    /// Writes a line of the gate's report into [`Refuses`].
    ///
    /// # Arguments
    ///
    /// * `line` - The line.
    fn say_nowhere(line: &str) {
        super::say_into(&mut Refuses, line);
    }

    /// A request whose report lines cannot be written still answers: a
    /// failed diagnostic never costs the answer.
    ///
    /// # Panics
    ///
    /// When the request does not answer, or answers uncut.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_whose_lines_cannot_be_written_still_answers() {
        let gate = Gate {
            report: super::Report {
                tick: Duration::from_millis(10),
                first: 1,
                say: say_nowhere,
            },
            ..Gate::with_deadline(Some(Duration::ZERO))
        };
        let ran = gate
            .run("t", std::future::pending(), || {
                while !borer_engine::cancel::Cancel::raised() {
                    std::thread::yield_now();
                }
                std::thread::sleep(Duration::from_millis(50));
                7
            })
            .await
            .expect("the request answers");
        assert_eq!((ran.answer, ran.cut), (7, true));
    }

    /// Work that returned just before its timer fired is not said to run
    /// on, nor to end late: the timer finds it settled.
    ///
    /// # Panics
    ///
    /// When a line is said, or the timer ticks on.
    #[tokio::test]
    async fn work_that_returned_before_its_timer_fired_is_not_said_to_run_on() {
        let report = super::Report {
            say: report_into,
            ..super::Report::STDERR
        };
        let late = super::Late::new("borer://quick".to_owned(), report);
        late.finished();
        let timer = late.runs_on(super::Overdue::Deadline(Duration::ZERO));
        let returned = tokio::time::timeout(Duration::from_secs(5), timer).await;
        late.ended();
        assert!(returned.is_ok(), "the timer returns at once");
        assert_eq!(said_of("borer://quick"), Vec::<String>::new());
    }

    /// A request the runtime drops while its work still runs, as it does
    /// every request when the session ends, is named on the gate's sink.
    ///
    /// # Panics
    ///
    /// When the line is missing or said more than once.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_dropped_while_its_work_runs_is_named() {
        let gate = Gate {
            report: super::Report {
                say: report_into,
                ..super::Report::STDERR
            },
            ..Gate::with_deadline(None)
        };
        let (began, started) = std::sync::mpsc::channel();
        let (release, freed) = std::sync::mpsc::channel::<()>();
        let request = tokio::spawn(async move {
            gate.run("borer://gone", std::future::pending(), move || {
                began.send(()).expect("the test waits");
                freed.recv().expect("the test releases the work");
            })
            .await
            .map(|_| ())
        });
        tokio::task::spawn_blocking(move || started.recv())
            .await
            .expect("the wait joins")
            .expect("the work began");
        request.abort();
        let dropped = request.await.expect_err("the request was dropped");
        assert!(dropped.is_cancelled(), "{dropped}");
        assert_eq!(
            said_of("borer://gone"),
            ["borer: borer://gone was dropped while its work still runs"]
        );
        release.send(()).expect("the work waits");
    }

    /// A request whose work runs on past its deadline is said to on the
    /// gate's sink: once when the deadline passes, again as it still runs,
    /// and once when it ends, each line naming the request.
    ///
    /// # Panics
    ///
    /// When a line is missing, out of place, or names another request.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_request_running_past_its_deadline_is_reported_until_it_ends() {
        let gate = Gate {
            report: super::Report {
                tick: Duration::from_millis(10),
                first: 2,
                say: report_into,
            },
            ..Gate::with_deadline(Some(Duration::ZERO))
        };
        let ran = gate
            .run("borer://index", std::future::pending(), || {
                while !borer_engine::cancel::Cancel::raised() {
                    std::thread::yield_now();
                }
                std::thread::sleep(Duration::from_millis(200));
            })
            .await
            .expect("the request answers");
        assert!(ran.cut);
        let said = said_of("borer://index");
        let (first, rest) = said.split_first().expect("a line");
        let (last, between) = rest.split_last().expect("two lines");
        assert_eq!(
            first,
            "borer: borer://index passed its deadline of 0 s; its work runs on"
        );
        assert!(last.starts_with("borer: borer://index ended "), "{said:?}");
        assert!(last.ends_with(" s past its deadline"), "{said:?}");
        assert!(between.len() >= 2, "{said:?}");
        for line in between {
            assert!(
                line.starts_with("borer: borer://index still runs "),
                "{said:?}"
            );
        }
    }

    /// A read is named by its URI without its options.
    ///
    /// # Panics
    ///
    /// When an option is kept.
    #[test]
    fn a_read_is_named_by_its_bare_uri() {
        assert_eq!(
            super::uri_name("borer://grep/key!limit=5"),
            "borer://grep/key"
        );
    }

    /// A batch whose deadline passed before it decompiled says of each text
    /// that it stopped: the workers it decompiles on carry the request's
    /// flag.
    ///
    /// The batch once decompiled on threads with no flag in force, so a cut
    /// batch ran every function whole.
    ///
    /// # Panics
    ///
    /// When a text of the cut batch is whole.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_batch_past_its_deadline_says_each_text_stopped() {
        use rmcp::handler::server::wrapper::Parameters;
        let mut code = vec![0xe8, 0x0b, 0x00, 0x00, 0x00]; // ASM: call 0x1010
        code.extend([0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax, 1; ret
        code.resize(0x10, 0xcc);
        code.extend([0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]); // ASM: mov eax, 2; ret
        let server = server_of(code);
        let gate = Gate::with_deadline(Some(Duration::ZERO));
        let ran = gate
            .run("t", std::future::pending(), move || {
                while !borer_engine::cancel::Cancel::raised() {
                    std::thread::yield_now();
                }
                server.decompile_batch(Parameters(crate::params::DecompileBatchParams {
                    filter: None,
                    max_functions: None,
                    out: None,
                    library: None,
                    overwrite: None,
                }))
            })
            .await
            .expect("the request answers");
        let text = ran.answer.expect("the batch answers");
        assert_eq!(text.matches("\n==== ").count(), 2, "{text}");
        assert_eq!(text.matches("// stopped: time limit").count(), 2, "{text}");
    }
}
