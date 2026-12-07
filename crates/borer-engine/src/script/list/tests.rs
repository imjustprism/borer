//! Tests of script lists.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

use rhai::{Dynamic, Engine, EvalAltResult, Scope};

use super::super::{HELP, Host, ScriptRun, run_with};
use super::{HELD_CELLS, Held, LIST_CELLS_MAX, List, Measure, Size, TEXT_MAX, Tally, register};
use crate::analysis::Analysis;
use crate::cancel::Cancel;
use crate::program::Program;

/// Runs a script over an analysis of `functions` copies of one
/// function, `0x10` bytes apart from `0x1000`.
///
/// # Arguments
///
/// * `functions` - How many functions the analysis holds.
/// * `code` - The script.
fn over(functions: u64, code: &str) -> ScriptRun {
    let (p, a) = analysis(functions);
    run_with(p, a, Arc::default(), code, &[], None)
}

/// Returns a program and an analysis of `functions` copies of one
/// function, `0x10` bytes apart from `0x1000`.
///
/// # Arguments
///
/// * `functions` - How many functions the analysis holds.
fn analysis(functions: u64) -> (Arc<Program>, Arc<Analysis>) {
    let p = Arc::new(Program::raw_x64(&[0xc3]));
    let mut a = Analysis::compute(&p);
    let one = a.functions[0].clone();
    a.functions = (0..functions)
        .map(|i| {
            let mut f = one.clone();
            f.entry = 0x1000 + i * 0x10;
            f.start = f.entry;
            f.end = f.entry + 1;
            f
        })
        .collect();
    a.finish_index(&p);
    (p, Arc::new(a))
}

/// Returns a script's host over [`analysis`].
///
/// # Arguments
///
/// * `functions` - How many functions the analysis holds.
fn host(functions: u64) -> Rc<Host> {
    let (program, analysis) = analysis(functions);
    Rc::new(Host {
        program,
        analysis,
        overlay: Arc::default(),
        run: RefCell::default(),
        args: Vec::new(),
        query: None,
        decompiles: Cell::new(0),
        queries: Cell::new(0),
        lists: Rc::default(),
    })
}

/// Returns `levels` lists, each holding the next, built past every
/// check a script's list goes through.
///
/// # Arguments
///
/// * `host` - Whose run the lists count against.
/// * `levels` - How many.
///
/// Each level is counted in the run's ledger as a list holding the
/// next would be, past its budget.
///
/// # Panics
///
/// When the empty innermost list is refused, a bug.
fn chain(host: &Host, levels: u32) -> List {
    (0..levels).fold(
        List::of(&host.lists, Vec::new()).unwrap_or_else(|e| panic!("{e}")),
        |inner, _| {
            let tally = Tally {
                size: Size::cells(1).plus(inner.0.cost()),
                ..Tally::default()
            };
            let ledger = &host.lists;
            ledger.held.set(
                ledger
                    .held
                    .get()
                    .plus(tally.size)
                    .plus(Size::cells(HELD_CELLS + 1)),
            );
            List(Rc::new(Held {
                items: vec![Dynamic::from(inner)],
                tally,
                room: HELD_CELLS + 1,
                ledger: Rc::clone(ledger),
            }))
        },
    )
}

/// A list behaves as an array does where a script reads it.
///
/// Its text, negative index, `contains`, `index_of`, `sort`, `to_array`, `for`,
/// and the errors of a bad index and a mixed sort; a copy is its own.
///
/// # Panics
///
/// When a list and an array answer differently.
#[test]
fn a_list_answers_as_an_array_does() {
    let run = over(
        1,
        r#"
        let l = list(); let a = [];
        for v in [3, 1, 2] { l.push(v); a.push(v); }
        l.sort(); a.sort();
        let b = l; b.push(9);
        let s = 0; for v in l { s += v; }
        print(`${l} ${a} ${l[-1]} ${l.contains(2)} ${l.contains("x")} ${l.index_of(3)} ${l.index_of(5)}`);
        print(`${l.to_array() == a} ${l.len} ${b.len} ${s} ${functions().len}`);
    "#,
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        ["[1, 2, 3] [1, 2, 3] 3 true false 2 -1", "true 3 4 6 1"]
    );
    for (bad, why) in [("x[5]", "index"), ("x.push(\"a\"); x.sort()", "sort")] {
        let error = |make: &str| {
            over(1, &format!("let x = {make}; x.push(1); {bad};"))
                .error
                .unwrap_or_default()
                .split(" (line")
                .next()
                .unwrap_or_default()
                .to_owned()
        };
        let (list, array) = (error("list()"), error("[]"));
        assert!(!list.is_empty(), "{why}");
        assert_eq!(list, array, "{why}");
    }
}

/// The same script prints the same bytes on every run.
///
/// # Panics
///
/// When two runs differ.
#[test]
fn a_list_script_prints_the_same_bytes_twice() {
    let code =
        "let l = list(); for f in functions() { l.push(f.entry); } print(l); print(functions());";
    let first = over(3, code);
    assert_eq!(first.error, None);
    assert_eq!(first, over(3, code));
    assert!(
        first.output[0].starts_with("[4096, 4112, 4128]"),
        "{first:?}"
    );
}

/// A list keeps the sandbox's limits.
///
/// A list longer than an array may be is refused with the array's own
/// error, and what the lists of a run hold together is capped, nested
/// in arrays or copied, where Rhai sees a list as size 0; a string still
/// stops at its own limit.
///
/// # Panics
///
/// When a limit does not stop the script.
#[test]
fn a_list_keeps_the_sandbox_limits() {
    let error = |code: &str| over(1, code).error.unwrap_or_default();
    let long = error("let l = list(); loop { l.push(0); }");
    assert!(long.contains("Size of array/BLOB too large"), "{long}");
    let nested = error(
        "let l = list(); for i in 0..100000 { l.push(i); } let a = []; loop { let b = l; b.push(0); a.push(b); }",
    );
    assert!(
        nested.contains("lists of one run hold together"),
        "{nested}"
    );
    let text =
        error("let l = list(); let s = \"x\"; for i in 0..20 { s += s; } loop { l.push(s); }");
    assert!(text.contains("lists of one run hold together"), "{text}");
    let doubled = error("let s = \"x\"; loop { s += s; }");
    assert!(doubled.contains("Length of string too large"), "{doubled}");
}

/// A list gives its budget back when its last copy goes.
///
/// A hundred lists of one 1 MiB string each, one alive at a time, hold
/// 1 MiB together though they took 100 MiB, past the 64 MiB a run's
/// lists may hold at once.
///
/// # Panics
///
/// When the dropped lists still count.
#[test]
fn a_dropped_list_gives_its_budget_back() {
    let run = over(
        1,
        "let s = \"x\"; for i in 0..20 { s += s; } let n = 0; for i in 0..100 { let l = list(); l.push(s); let c = l; c.push(1); n += c.len; } print(n);",
    );
    assert_eq!(run.error, None);
    assert_eq!(run.output, ["200"]);
}

/// A list answers the array methods and operators scripts use on the
/// listings, a function argument included.
///
/// # Panics
///
/// When a form answers differently from an array's.
#[test]
fn a_list_answers_the_old_array_forms() {
    let run = over(
        3,
        "
        let fs = functions();
        let big = fs.filter(|f| f.entry > 0x1000);
        print(`${type_of(big)} ${big.len} ${big[0].entry}`);
        let e = entries(); e[0] = 7; e[-1] = 9;
        print(`${e} ${e.index_of(|v| v > 100)} ${e.contains(9)} ${9 in e} ${e.is_empty} ${e.get(1)}`);
        print(`${fs == functions()} ${imports() == imports()} ${e != [7, 4112, 9]} ${e == [7, 4112, 9]}`);
        let x = list(); x.push(3); x.push(1); x.push(2);
        x.sort(|a, b| b - a); let y = x + [9]; x += [8]; x.insert(0, 5);
        print(`${x} ${y} ${type_of(y)} ${x.pop()} ${x.remove(0)} ${x}`);
        fs.push(0);
        print(`${fs.len} ${functions().len}`);
    ",
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        [
            "List 2 4112",
            "[7, 4112, 9] 1 true true false 4112",
            "true true false true",
            "[5, 3, 2, 1, 8] [3, 2, 1, 9] List 8 5 [3, 2, 1]",
            "4 3",
        ]
    );
}

/// A list nests at most [`DEPTH_MAX`] levels, by every way a value
/// goes into it.
///
/// A chain of a million lists, each pushed into the next, is refused at
/// the bound, as is one built with `append`; a chain at the bound
/// prints; and each method that adds a value keeps one 32 levels deep
/// and refuses one 33 deep.
///
/// # Panics
///
/// When a chain past the bound is kept, or one at it refused.
#[test]
fn a_list_nests_at_most_its_bound() {
    let refused =
        "Nesting of lists, arrays, maps and curried functions (at most 32 levels) too large";
    for add in ["b.push(a)", "b.append([a])"] {
        let deep = over(
            1,
            &format!("let a = list(); for i in 0..1000000 {{ let b = list(); {add}; a = b; }}"),
        );
        assert!(deep.error.unwrap_or_default().starts_with(refused), "{add}");
    }
    for (add, len) in [
        ("l.set(0, a)", 1),
        ("l.append([a])", 2),
        ("l.insert(0, a)", 2),
        ("l.pad(2, a)", 2),
        ("l.splice(0, 0, [a])", 2),
        ("l.for_each(|| this = a)", 1),
    ] {
        let run = |levels: u32| {
            over(
                1,
                &format!(
                    "let a = list(); for i in 0..{levels} {{ let b = list(); b.push(a); a = b; }} let l = list(); l.push(0); {add}; print(`${{l.len}} ${{to_string(l).len}}`);"
                ),
            )
        };
        let kept = run(31);
        assert_eq!(kept.error, None, "{add}");
        assert_eq!(
            kept.output,
            [format!("{len} {}", 66 + 3 * (len - 1))],
            "{add}"
        );
        assert!(
            run(32).error.unwrap_or_default().starts_with(refused),
            "{add}"
        );
    }
}

/// A list holds no closure that captures a variable, at any level,
/// since the variable could grow past the bound after it was measured.
///
/// # Panics
///
/// When the closure is kept.
#[test]
fn a_list_refuses_a_captured_variable() {
    let run = over(
        1,
        "let prev = list(); for i in 0..1000000 { let s = list(); let f = || s; let l = list(); l.push(f); s.push(prev); prev = l; }",
    );
    assert_eq!(
        run.error.as_deref(),
        Some(
            "Runtime error: a list holds no closure that captures a variable: the variable could change after the list measured it (line 1, position 90)"
        )
    );
}

/// Dropping a list a million levels deep takes it apart without
/// recursing.
///
/// # Panics
///
/// Never; without the loop the drop overflows the stack.
#[test]
fn a_deep_list_drops_without_recursion() {
    let h = host(1);
    let deep = chain(&h, 1_000_000);
    assert_ne!(h.lists.held.get(), Size::default());
    drop(deep);
    assert_eq!(h.lists.held.get(), Size::default());
}

/// A list a hundred thousand levels deep prints the 33 levels a list
/// may hold, then `[...]`.
///
/// # Panics
///
/// When the text differs; without the bound printing overflows the
/// stack.
#[test]
fn a_deep_list_prints_to_its_bound() {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    scope.push("deep", chain(&h, 100_000));
    let text = engine.eval_with_scope::<String>(&mut scope, "to_debug(deep)");
    assert_eq!(
        text.map_err(|e| e.to_string()),
        Ok(format!("{}[...]{}", "[".repeat(33), "]".repeat(33)))
    );
}

/// An array on the left of `==`, `!=`, `+` and `append` meets a list
/// as it meets an array; `+=` pushes it as one value, as Rhai's own
/// `+=` pushes any value that is not an array.
///
/// # Panics
///
/// When an operator answers differently.
#[test]
fn an_array_on_the_left_meets_a_list() {
    let run = over(
        1,
        "let e = entries(); let a = [1]; a.append(imports()); a.append(e); let b = [0] + functions(); let c = [2]; c += e; print(`${[4096] == e} ${[4096] != e} ${a} ${type_of(b)} ${b.len} ${c}`);",
    );
    assert_eq!(run.error, None);
    assert_eq!(run.output, ["true false [1, 4096] List 2 [2, [4096]]"]);
}

/// `[i] =` counts the old value out before the new one in, and the
/// list's depth drops with the deepest value it replaced.
///
/// Two 16 MiB strings each keep 23 MiB of storage, 46 MiB of the run's
/// 64 MiB string budget; replacing one with itself still fits, while
/// counting the new value without giving back the old, 69 MiB, would not. A list holding a chain 31 deep is 32 deep; once
/// that value is replaced, the list fits in another.
///
/// # Panics
///
/// When either is refused.
#[test]
fn setting_a_value_counts_the_net_and_the_new_depth() {
    let run = over(
        1,
        r#"
        let s = "x"; for i in 0..24 { s += s; }
        let l = list(); l.push(s); l.push(s); l[0] = s; l[1] = "y";
        let a = list(); for i in 0..31 { let b = list(); b.push(a); a = b; }
        let d = list(); d.push(a); d[0] = 0; let e = list(); e.push(d);
        print(`${l.len} ${e.len}`);
    "#,
    );
    assert_eq!(run.error, None);
    assert_eq!(run.output, ["2 1"]);
}

/// Taking, settling and replacing values keep the run's ledger and the
/// list's count of values per level exact.
///
/// A list of 7, a list holding 1 (its 23 cells and 3 for its boxes), and
/// "abc" (4 cells with its box) holds 32 cells and 3 bytes, two values at
/// level 1 and one at level 2, beside the inner list's own 23; taking the
/// inner list out leaves 5 cells and depth 1, settling after "abc" goes
/// leaves 1 cell, and replacing the values with the inner list counts 27
/// cells and depth 2.
///
/// # Panics
///
/// When a count is off.
#[test]
fn taking_settling_and_replacing_keep_the_counts() {
    let h = host(1);
    let ok = |r: Result<(), Box<EvalAltResult>>| r.unwrap_or_else(|e| panic!("{e}"));
    let inner = List::of(&h.lists, vec![Dynamic::from_int(1)]).unwrap_or_else(|e| panic!("{e}"));
    let values = vec![
        Dynamic::from_int(7),
        Dynamic::from(inner.clone()),
        "abc".into(),
    ];
    let mut list = List::of(&h.lists, values).unwrap_or_else(|e| panic!("{e}"));
    let state = |l: &List| {
        (
            l.0.tally.size,
            l.0.tally.reaches[1],
            l.0.tally.reaches[2],
            l.0.tally.depth(),
            h.lists.held.get(),
        )
    };
    let size = |cells, bytes| Size { cells, bytes };
    assert_eq!(state(&list), (size(32, 3), 2, 1, 2, size(79, 3)));
    let taken = list.take(1, 2).unwrap_or_else(|e| panic!("{e}"));
    assert!(taken.is::<List>());
    assert_eq!(state(&list), (size(5, 3), 2, 0, 1, size(52, 3)));
    let held = Rc::make_mut(&mut list.0);
    held.items.truncate(1);
    ok(held.settle());
    assert_eq!(state(&list), (size(1, 0), 1, 0, 1, size(48, 0)));
    ok(list.replace(vec![Dynamic::from(inner.clone())]));
    assert_eq!(state(&list), (size(27, 0), 0, 1, 2, size(72, 0)));
    drop((list, inner, taken));
    assert_eq!(h.lists.held.get(), Size::default());
}

/// A list's storage counts at its capacity, given back once under a
/// quarter of it is in use, down to twice the length; its record costs
/// 21 cells.
///
/// A thousand pushes grow the storage to 1024; popping to 255 shrinks it
/// to 510; padding to two million and splicing all away leaves only the
/// record; a thousand empty lists held in an array cost their records.
///
/// # Panics
///
/// When a count is off.
#[test]
fn storage_counts_at_its_capacity() {
    assert_eq!(
        (HELD_CELLS, LIST_CELLS_MAX, TEXT_MAX),
        (21, 134_217_749, 256 << 20)
    );
    assert!(
        HELP.contains("hold at most 134217728 cells plus one List's record")
            && HELP.contains("256 MiB a run")
    );
    let h = host(1);
    let row = h.function_map(&h.analysis.functions[0], super::super::Edges::Omitted);
    let row = Measure::of(&row, 1).map(|m| m.size.cells);
    assert_eq!(row.map_err(|e| e.to_string()), Ok(44));
    let mut list = List::of(&h.lists, Vec::new()).unwrap_or_else(|e| panic!("{e}"));
    for i in 0..1000 {
        list.push(Dynamic::from_int(i))
            .unwrap_or_else(|e| panic!("{e}"));
    }
    assert_eq!(
        (list.0.items.capacity(), h.lists.held.get()),
        (1024, Size::cells(2045))
    );
    while list.0.items.len() > 255 {
        let len = list.0.items.len();
        if let Err(e) = list.take(len - 1, len) {
            panic!("{e}");
        }
    }
    assert_eq!(
        (list.0.items.capacity(), h.lists.held.get()),
        (510, Size::cells(786))
    );
    drop(list);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    for (code, cells) in [
        (
            "let l = list(); l.pad(2000000, 0); l.splice(0, 2000000, []);",
            21,
        ),
        (
            "let a = []; for i in 0..1000 { a.push(list()); }",
            21 + 21_000,
        ),
    ] {
        let run = engine.run_with_scope(&mut scope, code);
        assert_eq!(
            (run.map_err(|e| e.to_string()), h.lists.held.get()),
            (Ok(()), Size::cells(cells)),
            "{code}"
        );
    }
}

/// A map costs its box and one leaf while its entries fit one, then
/// leaves at least five full and an internal node per five leaves.
///
/// A key
/// short enough to sit in its entry costs nothing more, a longer key its
/// heap in cells; a string value costs its box and its bytes.
///
/// A one-entry map of "ab" is 1 + 2 + 29 + 4 cells; eleven units fit one
/// leaf, 1 + 2 + 29 + 11; twelve split, 1 + 2 + 3 * 29 + 35 + 12.
///
/// # Panics
///
/// When a count is off.
#[test]
fn a_map_counts_its_value_bytes_and_long_keys() {
    let m = |key: &str| {
        let mut map = rhai::Map::new();
        map.insert(key.into(), "ab".into());
        Measure::of(&Dynamic::from_map(map), 1)
            .map(|m| m.size)
            .map_err(|e| e.to_string())
    };
    let size = |cells, bytes| Size { cells, bytes };
    assert_eq!(m("entry"), Ok(size(36, 2)));
    assert_eq!(m(&"k".repeat(23)), Ok(size(36, 2)));
    assert_eq!(m(&"k".repeat(24)), Ok(size(39, 2)));
    let units = |n: i32| {
        let map: rhai::Map = (0..n)
            .map(|i| (i.to_string().into(), Dynamic::UNIT))
            .collect();
        Measure::of(&Dynamic::from_map(map), 1)
            .map(|m| m.size)
            .map_err(|e| e.to_string())
    };
    assert_eq!(units(11), Ok(size(43, 0)));
    assert_eq!(units(12), Ok(size(137, 0)));
}

/// A method that fails partway keeps what it changed, as an array's
/// does, and a list given to `insert` stays a list.
///
/// # Panics
///
/// When a list and an array answer differently.
#[test]
fn a_failed_method_keeps_its_changes_as_an_array_does() {
    let run = over(
        1,
        r#"
        for x in [list(), []] {
            x.push(1); x.push(2);
            try { x.for_each(|| { if this == 2 { throw "stop"; } this = 9; }); } catch {}
            print(x);
        }
        let l = list(); let inner = list(); inner.push(1); l.insert(0, inner);
        print(type_of(l[0]));
    "#,
    );
    assert_eq!(run.error, None);
    assert_eq!(run.output, ["[9, 2]", "[9, 2]", "List"]);
}

/// The `functions(filter)` scan stops with the request's cancellation
/// once it is cancelled, handing out no partial listing.
///
/// # Panics
///
/// When the cancelled scan answers, or the other does not list all.
#[test]
fn the_named_scan_stops_once_cancelled() {
    let h = host(10_000);
    let flag = Cancel::new();
    let scan = || {
        h.named("")
            .map(|l| l.0.items.len())
            .map_err(|e| matches!(*e, EvalAltResult::ErrorTerminated(..)))
    };
    let whole = flag.within(scan);
    flag.raise();
    let cut = flag.within(scan);
    assert_eq!((whole, cut), (Ok(10_000), Err(true)));
}

/// A list placed in another counts at every value it holds each time,
/// however its storage is shared, so no walk reaches past the budget.
///
/// A hundred thousand copies of a list of a thousand, a million copies
/// of a list of a million compared, and a list doubled thirty times
/// are each refused before a walk could run away.
///
/// # Panics
///
/// When one is kept.
#[test]
fn a_placed_list_counts_every_value_it_holds() {
    let budget = "What the lists of one run hold together";
    for code in [
        "let x = list(); for i in 0..1000 { x.push(i); } let y = list(); for i in 0..100000 { y.push(x); } print(y.len);",
        "let x = list(); for i in 0..1000000 { x.push(i); } let y = list(); for i in 0..1000000 { y.push(x); } let z = y; print(y == z);",
        "let a = list(); a.push(0); for i in 0..30 { let b = list(); b.push(a); b.push(a); a = b; } print(a);",
    ] {
        let run = over(1, code);
        assert!(run.error.unwrap_or_default().starts_with(budget), "{code}");
    }
}

/// A list refuses every array method given a function's name instead
/// of the function.
///
/// Rhai would run the function on each value with `this` bound to it,
/// past the list's measure: a 32 MiB string written into a list of one
/// value, or a chain a hundred thousand deep.
///
/// # Panics
///
/// When a form runs.
#[test]
fn a_list_refuses_a_function_by_name() {
    for call in [
        "map(\"f\")",
        "filter(\"f\")",
        "some(\"f\")",
        "all(\"f\")",
        "dedup(\"f\")",
        "reduce(\"f\")",
        "reduce(\"f\", 0)",
        "reduce_rev(\"f\", 0)",
        "sort(\"f\")",
        "drain(\"f\")",
        "retain(\"f\")",
    ] {
        let name = call.split('(').next().unwrap_or_default();
        let run = over(
            1,
            &format!(
                "fn f() {{ let s = \"x\"; for i in 0..25 {{ s += s; }} this = s; true }} let l = list(); l.push(0); l.{call};"
            ),
        );
        assert_eq!(
            run.error.unwrap_or_default().split(" (line").next(),
            Some(format!("Runtime error: a list's {name} takes a function, not its name: pass Fn(\"name\")").as_str()),
            "{call}"
        );
    }
}

/// The text a run's lists print is capped together, and an array or a
/// map prints through the same bounded writer, Rhai's text for each.
///
/// Printing a list of one 32 MiB string twenty times stops at the
/// eighth, and an array holding it ten thousand times stops at the
/// string limit after two.
///
/// # Panics
///
/// When the text runs on, or an array or map prints otherwise.
#[test]
fn a_run_prints_its_lists_to_a_bound() {
    let big = "let s = \"x\"; for i in 0..25 { s += s; } let x = list(); x.push(s);";
    let error = |code: &str| over(1, &format!("{big} {code}")).error.unwrap_or_default();
    let repeated = error("for i in 0..20 { print(x); }");
    assert!(
        repeated.starts_with(
            "Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large"
        ),
        "{repeated}"
    );
    let held = error("let a = []; for i in 0..10000 { a.push(x); } print(a);");
    assert!(held.starts_with("Length of string too large"), "{held}");
    let run = over(
        1,
        r#"let l = list(); l.push(2); print([1, "a", #{"k": [l, 'c']}, ()]); print(#{"a b": 1.5});"#,
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        [r#"[1, "a", #{"k": [[2], c]}, ()]"#, r#"#{"a b": 1.5}"#]
    );
}

/// Interpolation, which hides a `to_string` error behind the type's name,
/// gets text cut within each cap with a marker naming why.
///
/// A list of a million strings of twenty control characters, each
/// written escaped, interpolates to 67108848 bytes, the values that fit
/// whole within the string limit, 67108864 bytes, and the marker, which
/// Rhai's `len` counts as 67108846 characters since the marker's
/// ellipsis takes three bytes; then a list
/// of one 32 MiB string, interpolated twenty times, is cut at what is
/// left of the run's text on the sixth and after it, its string left out
/// whole, so the text is its bracket and the marker.
///
/// # Panics
///
/// When a text is not cut, or cut past its cap.
#[test]
fn interpolation_cuts_a_list_at_each_cap() {
    let run = over(
        1,
        r#"
        let s = "x"; for i in 0..25 { s += s; }
        let e = ""; e.pad(20, '\x01'); let y = list(); y.pad(1000000, e);
        let t = `${y}`;
        print(`${t.len} ${t.ends_with("…[text cut: Length of string too large]")}`);
        let cut = 0; let last = "";
        y = list(); y.push(s);
        for i in 0..20 { last = `${y}`; if last.contains("…[text cut: ") { cut += 1; } }
        print(`${cut} ${last}`);
    "#,
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        [
            "67108846 true",
            "15 […[text cut: Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large]",
        ]
    );
}

/// A list inside a map writes as a JSON array in the map's `to_json`.
///
/// # Panics
///
/// When the JSON differs.
#[test]
fn a_list_writes_as_json() {
    let run = over(
        1,
        r#"let l = list(); let i = list(); i.push(2); l.push(1); l.push("a"); l.push(i); l.push(#{m: ()}); l.push([true]); print(#{k: l}.to_json());"#,
    );
    assert_eq!(run.error, None);
    assert_eq!(run.output, [r#"{"k":[1,"a",[2],{"m":null},[true]]}"#]);
}

/// A list finds arrays, maps, lists and listing rows as an array does,
/// each comparison with its own copy of the value, which `==` takes.
///
/// # Panics
///
/// When a value is not found, or a list and an array answer differently.
#[test]
fn a_list_finds_values_of_every_kind() {
    let run = over(
        3,
        "
        for x in [list(), []] {
            let i = list(); i.push(1); x.push([1]); x.push(#{a: 2}); x.push(i);
            print(`${x.contains([1])} ${x.contains(#{a: 2})} ${x.index_of(i)} ${i in x} ${x.contains([3])} ${x.index_of(#{a: 2}, 1)}`);
        }
        let fs = functions(); print(`${fs.index_of(fs[1])} ${fs[1] in fs}`);
        let a = entries(); let b = a; print(`${a.contains(4112)} ${b.index_of(4128)}`);
    ",
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        [
            "true true 0 true false 1",
            "true true 0 true false 1",
            "1 true",
            "true 2"
        ]
    );
}

/// A listing looks at the cancel flag once more after its last row, so
/// a cancel raised after the last periodic look hands out nothing.
///
/// # Panics
///
/// When the listing answers.
#[test]
fn a_listing_looks_once_more_after_its_last_row() {
    let h = host(1);
    let flag = Cancel::new();
    let got = flag.within(|| {
        h.list(0..10_i64, |i| {
            if i == 9 {
                flag.raise();
            }
            Some(Dynamic::from_int(i))
        })
        .map(|l| l.0.items.len())
        .map_err(|e| matches!(*e, EvalAltResult::ErrorTerminated(..)))
    });
    assert_eq!(got, Err(true));
}

/// Replacing a value credits what a list it held alone releases before
/// the limit is checked, and a refused value leaves the old one.
///
/// With 500 cells left, a list of a thousand held alone (2021 cells, 2022
/// placed) gives way to one of 1500 (3022 placed); with 1000 left, that
/// list does not give way to one of 5000 (10022 placed), whose
/// own 10021 cells go back as it is dropped.
///
/// # Panics
///
/// When the first is refused, the second kept, or a count is off.
#[test]
fn replacing_a_value_credits_what_it_releases() {
    let h = host(1);
    let of = |n: i64| {
        List::of(&h.lists, (0..n).map(Dynamic::from_int).collect())
            .unwrap_or_else(|e| panic!("{e}"))
    };
    let mut l = of(0);
    l.push(Dynamic::from(of(1000)))
        .unwrap_or_else(|e| panic!("{e}"));
    let new = Dynamic::from(of(1500));
    let bigger = Dynamic::from(of(5000));
    let ledger = &h.lists;
    ledger.held.set(Size::cells(LIST_CELLS_MAX - 500));
    assert_eq!(l.set(0, new).map_err(|e| e.to_string()), Ok(()));
    assert_eq!(ledger.held.get(), Size::cells(LIST_CELLS_MAX - 1521));
    ledger.held.set(Size::cells(LIST_CELLS_MAX - 1000));
    assert!(l.set(0, bigger).is_err());
    let kept = l.0.items[0].read_lock::<List>().map(|k| k.0.items.len());
    assert_eq!(
        (kept, ledger.held.get()),
        (Some(1500), Size::cells(LIST_CELLS_MAX - 11_021))
    );
}

/// Text cut at a cap holds no spare storage and leaves out a value that
/// does not fit whole.
///
/// Its marker is always whole: within the cap when it fits, else past it,
/// after the opening bracket alone, and counted, never shorter text that
/// looks whole.
///
/// With 150, 10 or no bytes of the run's text left, a list of a
/// thousand-byte string writes its bracket and the marker, and counts the
/// room it had or the text, whichever is more.
///
/// # Panics
///
/// When the text holds more storage than bytes, or is cut without its
/// marker or its count.
#[test]
fn cut_text_holds_no_spare_storage() {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    let made = engine.run_with_scope(
        &mut scope,
        "let s = \"\"; s.pad(1000, 'x'); let l = list(); l.push(s);",
    );
    assert_eq!(made.map_err(|e| e.to_string()), Ok(()));
    let cut = "[…[text cut: Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large]";
    for (left, counted) in [(150, TEXT_MAX), (10, TEXT_MAX + 115), (0, TEXT_MAX + 125)] {
        h.lists.printed.set(TEXT_MAX - left);
        let text = engine.eval_with_scope::<rhai::ImmutableString>(&mut scope, "to_string(l)");
        let text = text.unwrap_or_else(|e| panic!("{e}"));
        let raw: &super::Smart = text.as_ref();
        assert_eq!((raw.is_inline(), raw.capacity()), (false, raw.len()));
        assert_eq!(text.as_str(), cut, "{left}");
        assert_eq!(h.lists.printed.get(), counted, "{left}");
    }
}

/// Interpolation and string `+`, which show the type's name for an error,
/// get the marker once the run's text is too short for it.
///
/// Seven texts of a 32 MiB string and one of 33554258 bytes leave 146 bytes;
/// a list of a 200-byte string is then cut to its bracket and the marker
/// within them, then twice past them.
///
/// # Panics
///
/// When a text shows the type's name.
#[test]
fn a_cut_past_the_run_text_keeps_its_marker() {
    let run = over(
        1,
        r#"let s = ""; s.pad(33554432, 'x'); let x = list(); x.push(s); for i in 0..7 { to_string(x); } x = (); s = (); let p = ""; p.pad(33554254, 'y'); let y = list(); y.push(p); to_string(y); y = (); p = (); let q = ""; q.pad(200, 'q'); let z = list(); z.push(q); print(`${z}`); print(`${z}`); print("z=" + z);"#,
    );
    let cut = "[…[text cut: Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large]";
    assert_eq!(
        (run.error, run.output),
        (
            None,
            vec![cut.to_owned(), cut.to_owned(), format!("z={cut}")]
        )
    );
}

/// A value elided past the depth bound is not copied or walked first.
///
/// Four hundred lists each holding an array of two million values, nested
/// 31 arrays deep, print each list as `[[...]]`, 3662 bytes in all, the
/// lists counting 7 each; copying each array to print it would walk 800
/// million values. An array inside is read in place, never handed to
/// Rhai's `to_debug` as a copy.
///
/// # Panics
///
/// When the text differs or is not counted.
#[test]
fn an_elided_value_costs_nothing_to_print() {
    let run = over(
        1,
        "let b = []; b.pad(2000000, 0); let l = list(); l.push(b); let a = []; a.pad(400, l); let w = a; for i in 0..31 { w = [w]; } print(w); print(w.to_string().len);",
    );
    let lists = vec!["[[...]]"; 400].join(", ");
    let text = format!("{}{lists}{}", "[".repeat(32), "]".repeat(32));
    assert_eq!(
        (run.error, run.output),
        (None, vec![text, "3662".to_owned()])
    );
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    engine.register_fn("to_debug", |_: &mut rhai::Array| "copied");
    let nested = engine.eval::<String>(
        "let b = []; b.pad(2000000, 0); let l = list(); l.push(b); let w = [l]; for i in 0..31 { w = [w]; } w.to_string()",
    );
    let text = format!("{}[[...]]{}", "[".repeat(32), "]".repeat(32));
    assert_eq!(nested.map_err(|e| e.to_string()), Ok(text));
    assert_eq!(h.lists.printed.get(), 7);
}

/// A list cut at the outermost level counts the room it had, which it may
/// have written before the cut, so cutting the same list again and again
/// spends the run's text.
///
/// A list of 20 million control characters, 120 MB escaped, is cut at the
/// string limit four times, each counting 67108864 bytes, and the fifth
/// time names the run's cap.
///
/// # Panics
///
/// When a cut counts only what it kept.
#[test]
fn a_cut_list_counts_its_room() {
    let want = [
        (STRING_CUT, 67_108_864),
        (STRING_CUT, 134_217_728),
        (STRING_CUT, 201_326_592),
        (STRING_CUT, 268_435_456),
        (SPENT_CUT, 268_435_581),
    ];
    assert_eq!(
        five_texts("l.to_string()"),
        want.map(|(t, n)| (t.to_owned(), n))
    );
}

/// The text of a list cut at the string limit.
const STRING_CUT: &str = "[…[text cut: Length of string too large]";

/// The text of a list cut once the run's text is spent.
const SPENT_CUT: &str = "[…[text cut: Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large]";

/// Returns the text of five runs of `code` over `l`, a list of 20 million
/// control characters, 120 MB escaped, and `w`, an array holding it, each
/// with what the run's lists have printed after it.
///
/// # Arguments
///
/// * `code` - The expression.
///
/// # Panics
///
/// When the list cannot be made or a text fails.
fn five_texts(code: &str) -> [(String, usize); 5] {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    let made = engine.run_with_scope(
        &mut scope,
        r#"let s = ""; s.pad(20000000, '\x01'); let l = list(); l.push(s); s = (); let w = [l];"#,
    );
    assert_eq!(made.map_err(|e| e.to_string()), Ok(()));
    [(); 5].map(|()| {
        let text = engine.eval_with_scope::<rhai::ImmutableString>(&mut scope, code);
        let text = text.unwrap_or_else(|e| panic!("{e}")).to_string();
        (text, h.lists.printed.get())
    })
}

/// A blob inside an array or a list prints in place as Rhai's `to_debug`
/// writes it, never copied for it.
///
/// With `to_debug` of a blob overridden to say "copied", `[b, l]` of a
/// two-byte blob and a list of a three-byte blob still prints the bytes.
///
/// # Panics
///
/// When a blob is handed to `to_debug`.
#[test]
fn a_blob_prints_in_place() {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    engine.register_fn("to_debug", |_: &mut rhai::Blob| "copied");
    let text =
        engine.eval::<String>("let l = list(); l.push(blob(3, 0x41)); to_string([blob(2, 1), l])");
    assert_eq!(
        text.map_err(|e| e.to_string()),
        Ok("[[0101], [[414141]]]".to_owned())
    );
}

/// A list whose text fails at its room counts the room against the run's
/// text, so a failed print still costs what it may have written.
///
/// An array holding a list of 20 million control characters, 120 MB
/// escaped, is cut at the string limit and counts the list's room,
/// 67108862 bytes, each time, until what is left of the run's text, 8
/// bytes, names that cap.
///
/// # Panics
///
/// When a failed list counts nothing.
#[test]
fn a_failed_list_counts_its_room() {
    let want = [
        (STRING_CUT, 67_108_862),
        (STRING_CUT, 134_217_724),
        (STRING_CUT, 201_326_586),
        (STRING_CUT, 268_435_448),
        (SPENT_CUT, 268_435_456),
    ];
    assert_eq!(
        five_texts("w.to_string()"),
        want.map(|(t, n)| (t.to_owned(), n))
    );
}

/// A string a list holds counts at the storage it keeps, not its length,
/// so a string truncated from 64 MiB to one byte fills the run's string
/// budget at once.
///
/// # Panics
///
/// When the first one fits.
#[test]
fn a_list_counts_a_string_at_its_capacity() {
    let run = over(
        1,
        "let keep = list(); for i in 0..2 { let s = \"\"; s.pad(67108864, 'x'); s.truncate(1); keep.push(s); }",
    );
    assert!(
        run.error
            .unwrap_or_default()
            .starts_with("What the lists of one run hold together"),
    );
}

/// A map's JSON stops at the string limit, or at what is left of the
/// run's text with the run's error, and a function writes as its name.
///
/// # Panics
///
/// When a write runs on, or names the wrong limit.
#[test]
fn json_stops_at_each_cap() {
    let error = |code: &str| over(1, code).error.unwrap_or_default();
    let long = error(
        "let l = list(); l.pad(2000000, 0); let a = []; a.pad(2000000, l); print(#{a: a}.to_json());",
    );
    assert!(long.starts_with("Length of string too large"), "{long}");
    let spent = error(
        "let s = \"x\"; for i in 0..25 { s += s; } let x = list(); x.push(s); for i in 0..7 { let t = to_string(x); } print(#{a: x}.to_json());",
    );
    assert!(spent.starts_with("Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large"), "{spent}");
    let named = over(
        1,
        r#"let l = list(); l.push(Fn("f")); print(#{f: Fn("f"), l: l}.to_json());"#,
    );
    assert_eq!(
        (named.error, named.output),
        (None, vec![r#"{"f":"f","l":["f"]}"#.to_owned()])
    );
}

/// A JSON write stops once the request is cancelled, through an array or
/// a blob alike, at its next look.
///
/// # Panics
///
/// When a write runs past the cancel.
#[test]
fn json_stops_once_cancelled() {
    let flag = Cancel::new();
    flag.raise();
    for value in [
        Dynamic::from_array(vec![Dynamic::from_int(0); 5000]),
        Dynamic::from_blob(vec![0; 5000]),
    ] {
        let mut map = rhai::Map::new();
        map.insert("v".into(), value);
        let stopped =
            flag.within(|| super::json_map(&map, &mut String::new(), usize::MAX, &mut 0, 1));
        assert_eq!(stopped, Err(super::Stop::Cancelled));
    }
}

/// A value that holds itself through a closure's captured variable, or
/// nests past the bound, stops a JSON write with an error.
///
/// A plain
/// array nested 5,000 deep, or a plain map 1,000 deep, prints to the
/// bound; Rhai itself overflows the stack building a map 5,000 deep.
///
/// # Panics
///
/// When a write recurses past its bound or names the wrong error.
#[test]
fn json_and_printing_stop_at_a_bound() {
    let error = |code: &str| over(1, code).error.unwrap_or_default();
    for code in [
        "let x = 0; let f = || x; x = f; print(#{a: x}.to_json());",
        "let m = #{}; let f = || m; m.a = f; print(m.to_json());",
    ] {
        let e = error(code);
        assert!(
            e.contains("to_json writes no closure that captures a variable"),
            "{code}: {e}"
        );
    }
    let deep = "let a = []; for i in 0..5000 { a = [a]; }";
    let e = error(&format!("{deep} print(#{{a: a}}.to_json());"));
    assert!(
        e.starts_with("Nesting of lists, arrays, maps and curried functions"),
        "{e}"
    );
    let run = over(
        1,
        &format!("{deep} print(a); let m = #{{}}; for i in 0..1000 {{ m = #{{k: m}}; }} print(m);"),
    );
    let mut maps = "#{\"k\": ".repeat(33);
    maps.push_str("#{...}");
    maps.push_str(&"}".repeat(33));
    let arrays = format!("{}[...]{}", "[".repeat(33), "]".repeat(33));
    assert_eq!((run.error, run.output), (None, vec![arrays, maps]));
}

/// An array counts its spare slots and a blob its storage, so one cleared
/// still costs what it keeps.
///
/// # Panics
///
/// When a count is off.
#[test]
fn a_cleared_array_or_blob_counts_its_storage() {
    let m = |value: Dynamic| {
        Measure::of(&value, 1)
            .map(|m| m.size)
            .map_err(|e| e.to_string())
    };
    let mut array = vec![Dynamic::UNIT; 1000];
    array.clear();
    let mut blob = vec![0_u8; 1000];
    blob.clear();
    assert_eq!(m(Dynamic::from_array(array)), Ok(Size::cells(1003)));
    assert_eq!(m(Dynamic::from_blob(blob)), Ok(Size::cells(1003)));
    assert_eq!(
        m(Dynamic::from_array(vec![Dynamic::UNIT; 3])),
        Ok(Size::cells(6))
    );
}

/// Taking from a shared list counts the copy before it is made.
///
/// A shared list of three one-cell values taken down to two counts a new
/// record of 21 cells, two slots and two values; refused, the list keeps
/// all three and the ledger is unchanged.
///
/// # Panics
///
/// When a count is off.
#[test]
fn taking_from_a_shared_list_counts_the_copy_first() {
    let h = host(1);
    let values = vec![
        Dynamic::from_int(1),
        Dynamic::from_int(2),
        Dynamic::from_int(3),
    ];
    let mut list = List::of(&h.lists, values).unwrap_or_else(|e| panic!("{e}"));
    let shared = list.clone();
    let before = h.lists.held.get();
    assert_eq!(before, Size::cells(21 + 3 + 3));
    let taken = list.take(0, 1).map_err(|e| e.to_string());
    assert_eq!(taken.map(|v| v.as_int().ok()), Ok(Some(1)));
    assert_eq!(h.lists.held.get(), Size::cells(27 + 21 + 2 + 2));
    drop(list);
    h.lists.held.set(Size::cells(LIST_CELLS_MAX - 3));
    let mut again = shared.clone();
    assert!(again.take(0, 1).is_err());
    assert_eq!(
        (
            again.0.items.len(),
            shared.0.items.len(),
            h.lists.held.get()
        ),
        (3, 3, Size::cells(LIST_CELLS_MAX - 3))
    );
}

/// A list printed inside an array or a map counts its own text against the
/// run's once, the array or map around it not at all.
///
/// Once the run's text is spent the array or map is cut at the list with
/// the marker naming why.
///
/// With all the run's text left, `[a]` of a list of "ab" prints 8 bytes and
/// counts the list's 6; the list inside another list counts once, in the
/// outer's 8; `#{k: a}` writes JSON that counts the list's 6. With none
/// left, `[l]`, `#{k: l}` and `${[l]}` of a list of a thousand-byte string
/// each print their bracket and the marker and count nothing, and
/// `#{k: 1}` still writes its JSON.
///
/// # Panics
///
/// When a text is counted twice or with what is around it, or a list
/// prints past what is left.
#[test]
fn a_list_inside_an_array_or_map_counts_against_the_run_text() {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    let made = engine.run_with_scope(
        &mut scope,
        "let a = list(); a.push(\"ab\"); let s = \"\"; s.pad(1000, 'x'); let l = list(); l.push(s);",
    );
    assert_eq!(made.map_err(|e| e.to_string()), Ok(()));
    let mut text = |code: &str| {
        engine
            .eval_with_scope::<rhai::ImmutableString>(&mut scope, code)
            .map(|t| t.to_string())
            .map_err(|e| e.to_string())
    };
    assert_eq!(text("to_string([a])"), Ok(r#"[["ab"]]"#.to_owned()));
    assert_eq!(h.lists.printed.get(), 6);
    assert_eq!(
        text("let o = list(); o.push(a); to_string(o)"),
        Ok(r#"[["ab"]]"#.to_owned())
    );
    assert_eq!(h.lists.printed.get(), 14);
    assert_eq!(text("#{k: a}.to_json()"), Ok(r#"{"k":["ab"]}"#.to_owned()));
    assert_eq!(h.lists.printed.get(), 20);
    let marker = "…[text cut: Text of the lists one run prints (at most 268435456 bytes, arrays and maps around them not counted) too large]";
    for (code, open) in [
        ("to_string([l])", "["),
        ("to_string(#{k: l})", "#{"),
        ("`${[l]}`", "["),
    ] {
        h.lists.printed.set(TEXT_MAX);
        assert_eq!(text(code), Ok(format!("{open}{marker}")), "{code}");
        assert_eq!(h.lists.printed.get(), TEXT_MAX, "{code}");
    }
    assert_eq!(text("#{k: 1}.to_json()"), Ok(r#"{"k":1}"#.to_owned()));
}

/// Text with no list in it prints as Rhai prints it however much the run
/// has printed, and does not spend the run's list text.
///
/// Twenty texts of an array of a million ten-letter strings, 280 MB, then
/// `[1, 2]` writes 6 bytes and prints; three hundred interpolations of an
/// array of a million-byte string, 300 MB, then an array, a map and the
/// map's JSON print whole.
///
/// # Panics
///
/// When plain text is cut, emptied or refused.
#[test]
fn text_with_no_list_prints_as_rhai_does() {
    let run = over(
        1,
        r#"let a = []; a.pad(1000000, "abcdefghij"); for i in 0..20 { let s = a.to_string(); } print(to_string([1, 2]).len); print([1, 2]);"#,
    );
    assert_eq!(
        (run.error, run.output),
        (None, vec!["6".to_owned(), "[1, 2]".to_owned()])
    );
    let run = over(
        1,
        r#"let s = ""; s.pad(1000000, 'x'); let a = [s]; for i in 0..300 { let t = `${a}`; } print(`${[1, 2]}|${#{k: 1}}|`); print([1, 2]); print(#{k: 1}.to_json());"#,
    );
    assert_eq!(
        (run.error, run.output),
        (
            None,
            vec![
                r#"[1, 2]|#{"k": 1}|"#.to_owned(),
                "[1, 2]".to_owned(),
                r#"{"k":1}"#.to_owned()
            ]
        )
    );
}

/// A call that copies a list's values for a while counts the copy against
/// the run's budget before making it, and refuses it past the budget
/// leaving the count as it was.
///
/// With 10 cells left, each of `to_array`, an array on the left of `==`, an
/// empty list compared with the list, `for_each` on the list held alone,
/// and `==` on a list shared with `m` copies a thousand values and fails.
///
/// # Panics
///
/// When a copy is made past the budget or the count changes.
#[test]
fn a_copy_lent_to_a_call_counts_against_the_budget() {
    let h = host(1);
    let mut engine = Engine::new();
    register(&mut engine, &h);
    let mut scope = Scope::new();
    let made = engine.run_with_scope(
        &mut scope,
        "let l = list(); l.pad(1000, 0); let e = list();",
    );
    assert_eq!(made.map_err(|e| e.to_string()), Ok(()));
    let full = Size::cells(LIST_CELLS_MAX - 10);
    let mut refused = |code: &str| {
        h.lists.held.set(full);
        let e = engine
            .run_with_scope(&mut scope, code)
            .map_err(|e| e.to_string());
        let named = e.is_err_and(|e| e.starts_with("What the lists of one run hold together"));
        (named, h.lists.held.get() == full)
    };
    for code in [
        "to_array(l);",
        "[0] == l;",
        "e == l;",
        "l.for_each(|| ());",
        "let m = l; l == [0];",
    ] {
        assert_eq!(refused(code), (true, true), "{code}");
    }
}

/// An array whose lists each hold an 11-million-character string of
/// escaped control characters stops at the first list that does not fit,
/// instead of writing each of a million lists to its own cap.
///
/// # Panics
///
/// When the text is not cut within the string limit.
#[test]
fn a_cut_inside_a_text_stops_the_text() {
    let run = over(
        1,
        r#"let s = ""; s.pad(11200000, '\x01'); let l = list(); l.push(s); let a = []; a.pad(1000000, l); let t = a.to_string(); print(`${t.len <= 67108864} ${t.contains("…[text cut: ")}`);"#,
    );
    assert_eq!(
        (run.error, run.output),
        (None, vec!["true true".to_owned()])
    );
}

/// A map's JSON parses as JSON: control characters, quotes and
/// backslashes escaped in keys and strings, a character as a string, and
/// numbers, booleans, units and lists as JSON writes them.
///
/// # Panics
///
/// When the text does not parse, or parses to other values.
#[test]
fn json_parses_as_json() {
    let run = over(
        1,
        r#"let l = list(); l.push(1); l.push("a"); print(#{"k\x01": "a\x01\"\\", c: 'x', f: 1.5, n: 3, b: true, u: (), l: l}.to_json());"#,
    );
    assert_eq!(run.error, None);
    let parsed: Result<serde_json::Value, _> = serde_json::from_str(&run.output.concat());
    let expected = serde_json::json!({
        "k\u{1}": "a\u{1}\"\\",
        "c": "x",
        "f": 1.5,
        "n": 3,
        "b": true,
        "u": null,
        "l": [1, "a"]
    });
    assert_eq!(parsed.map_err(|e| e.to_string()), Ok(expected));
}

/// A copy made on write is measured again, so an array whose spare
/// storage the copy dropped leaves no stale count once taken out.
///
/// # Panics
///
/// When the copy's count differs from a fresh measure of its values.
#[test]
fn a_copy_on_write_counts_what_the_copy_holds() {
    let h = host(1);
    let mut array = Vec::with_capacity(1024);
    array.push(Dynamic::from_int(1));
    let values = vec![Dynamic::from_array(array)];
    let mut list = List::of(&h.lists, values).unwrap_or_else(|e| panic!("{e}"));
    let alias = list.clone();
    list.push(Dynamic::from_int(2))
        .unwrap_or_else(|e| panic!("{e}"));
    let taken = list.take(0, 1).map_err(|e| e.to_string());
    assert_eq!(taken.map(|v| v.is_array()), Ok(true));
    drop(alias);
    let fresh = Measure::all(&list.0.items)
        .map(|t| t.size)
        .map_err(|e| e.to_string());
    assert_eq!(fresh, Ok(list.0.tally.size));
    assert_eq!(h.lists.held.get(), list.0.cost());
}

/// A function pointer, an array, a blob and a list each count their box
/// beside their values.
///
/// # Panics
///
/// When a count is off.
#[test]
fn boxed_values_count_their_boxes() {
    let m = |value: Dynamic| {
        Measure::of(&value, 1)
            .map(|m| m.size.cells)
            .map_err(|e| e.to_string())
    };
    let f = rhai::FnPtr::new("f")
        .map(Dynamic::from)
        .map_err(|e| e.to_string());
    assert_eq!(f.and_then(m), Ok(4));
    assert_eq!(m(Dynamic::from_array(vec![Dynamic::from_int(1)])), Ok(4));
    assert_eq!(m(Dynamic::from_blob(vec![7])), Ok(4));
    let h = host(1);
    let list = List::of(&h.lists, Vec::new()).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(m(Dynamic::from(list)), Ok(1 + 21 + 3));
}

/// A script cannot curry a function, which would grow the function's
/// arguments past any measure.
///
/// # Panics
///
/// When curry runs.
#[test]
fn a_script_cannot_curry() {
    for code in [
        "let f = Fn(\"x\"); f = f.curry(1);",
        "let f = curry(Fn(\"x\"), 1);",
    ] {
        let error = over(1, code).error.unwrap_or_default();
        assert!(error.starts_with("Syntax error: "), "{code}: {error}");
    }
}

/// A list meets an array's edge cases as an array does.
///
/// `set` and `get` clamp an index below the start to the first value
/// and ignore one past the end, `+=` pushes a value that is no
/// collection and concatenates one that is, a constant refuses a method
/// that changes it, and changing a copy that shares its values copies
/// only what is left.
///
/// # Panics
///
/// When a case answers otherwise.
#[test]
fn a_list_meets_the_edge_cases() {
    let run = over(
        1,
        r#"
        for l in [list(), []] {
            l.push(1); l.push(2); l.push(3);
            l.set(-5, 9); l.set(7, 8); l += 4; l += [5];
            print(`${l} ${l.get(-5)} ${l.get(3)} ${l.get(10)}|`);
        }
        let l = list(); l += entries(); print(l);
        let s = "x"; for i in 0..25 { s += s; } s += "y";
        let a = list(); a.push(1); a.push(s); let b = a; b.truncate(1); let c = a; c.clear();
        print(`${a.len} ${b.len} ${c.len}`);
    "#,
    );
    assert_eq!(run.error, None);
    assert_eq!(
        run.output,
        [
            "[9, 2, 3, 4, 5] 9 4 |",
            "[9, 2, 3, 4, 5] 9 4 |",
            "[4096]",
            "2 1 0"
        ]
    );
    for call in [
        "push(1)",
        "sort()",
        "pop()",
        "insert(0, 1)",
        "clear()",
        "set(0, 1)",
    ] {
        let run = over(1, &format!("const C = entries(); C.{call};"));
        assert!(run.error.unwrap_or_default().contains("constant"), "{call}");
    }
    let read = over(
        1,
        "const C = entries(); print(`${C.len} ${C.index_of(4096)} ${C.filter(|v| v > 0).len}`);",
    );
    assert_eq!((read.error, read.output), (None, vec!["1 0 1".to_owned()]));
}
