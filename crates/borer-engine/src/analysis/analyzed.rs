//! What an answer read from the file alone knows of the program's code:
//! the analysis held, one not computed yet, or one the engine never
//! computes for the architecture.

use super::Analysis;
use crate::program::{Feature, Program};

/// Why an answer read from the file alone says nothing a front end has
/// not yet analyzed: a code tool would analyze the binary first.
pub const NOT_YET: &str = "not yet analyzed; a tool that reads code analyzes the binary first";

/// What an answer read from the file alone knows of the program's code.
#[derive(Debug, Clone)]
pub enum Analyzed<'a> {
    /// The analysis is held; the answer says what it adds.
    Held(&'a Analysis),
    /// None is held yet; the text says what computes it or answers instead.
    NotYet(&'a str),
    /// The engine does not discover the architecture's functions; the
    /// sentence [`Program::refuses`] gives.
    Never(String),
}

impl<'a> Analyzed<'a> {
    /// Returns what an answer about `program` knows of its code, given the
    /// analysis a front end holds.
    ///
    /// An architecture whose functions the engine does not discover is
    /// [`Analyzed::Never`] whatever is held: the empty analysis a front
    /// end keeps for such a file finds no reference, and read as the
    /// program's own it would mark every import unreferenced.
    ///
    /// # Arguments
    ///
    /// * `program` - The program the answer reads.
    /// * `held` - The analysis held for it, `None` before one is computed.
    /// * `not_yet` - What to say when none is held: what computes it or
    ///   answers instead.
    #[must_use]
    pub fn of(program: &Program, held: Option<&'a Analysis>, not_yet: &'a str) -> Self {
        match (program.refuses(Feature::Discover), held) {
            (Some(why), _) => Self::Never(why),
            (None, Some(a)) => Self::Held(a),
            (None, None) => Self::NotYet(not_yet),
        }
    }

    /// Returns the analysis held, `None` where none is.
    #[must_use]
    pub const fn held(&self) -> Option<&'a Analysis> {
        match self {
            Self::Held(a) => Some(a),
            Self::NotYet(_) | Self::Never(_) => None,
        }
    }

    /// Returns why the answer leaves out what the analysis would add,
    /// `None` where it is held.
    #[must_use]
    pub fn missing(&self) -> Option<&str> {
        match self {
            Self::Held(_) => None,
            Self::NotYet(why) => Some(why),
            Self::Never(why) => Some(why),
        }
    }
}
