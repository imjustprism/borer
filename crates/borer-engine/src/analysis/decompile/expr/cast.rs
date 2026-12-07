//! The conversion a cast makes, as the instruction that made it says.

use super::{Expr, Ty};

/// Whether the integer a conversion reads is signed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Sign {
    /// Two's complement at its width.
    Signed,
    /// Zero-extended.
    Unsigned,
}

impl Sign {
    /// Returns the sign a value of a signed or an unsigned type reads at.
    ///
    /// # Arguments
    ///
    /// * `signed` - The type is signed.
    pub(in crate::analysis::decompile) const fn of(signed: bool) -> Self {
        if signed { Self::Signed } else { Self::Unsigned }
    }
}

/// The conversion an [`Expr::Cast`] makes, as the instruction that made
/// it says.
///
/// A conversion to an integer and one to a float are distinct types, so
/// the target a cast names is of the class its conversion makes
/// ([`IntCast::cast`], [`FloatCast::cast`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum CastKind {
    /// A conversion to an integer type.
    Int(IntCast),
    /// A conversion to a float type.
    Float(FloatCast),
}

/// A conversion to an integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum IntCast {
    /// An integer zero-extended to a wider type.
    Zext,
    /// An integer cut to its low bits.
    Trunc,
    /// A float truncated toward zero to a signed integer (`cvttsd2si`,
    /// `fisttp`).
    ///
    /// A rounding one converts a
    /// [`crate::analysis::decompile::helper::Helper::Rint`]. An unsigned
    /// conversion (`fcvtzu`) is a
    /// [`crate::analysis::decompile::helper::Helper::RoundToInt`], not a cast.
    FromFloat(FloatWidth),
}

/// The width of the float a conversion to an integer reads, as its
/// instruction reads it (`cvttss2si` a single, `cvttsd2si` a double).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum FloatWidth {
    /// A 32-bit float.
    Single,
    /// A 64-bit float.
    Double,
}

impl FloatWidth {
    /// Returns the width in bits.
    pub(in crate::analysis::decompile) fn bits(self) -> u8 {
        match self {
            FloatWidth::Single => 32,
            FloatWidth::Double => 64,
        }
    }
}

/// A conversion to a float type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum FloatCast {
    /// An integer of this sign converted to the nearest float.
    FromInt(Sign),
    /// A float rounded or widened to another width.
    ///
    /// A float operation that carries no width of its own is held at the
    /// width its instruction computed.
    Resize,
    /// Integer bits taken as the float they encode, the number unconverted.
    Encoding,
}

impl CastKind {
    /// Tells whether the integer this conversion makes is signed: a float
    /// truncated to an integer.
    pub(in crate::analysis::decompile) fn signed(self) -> bool {
        match self {
            CastKind::Int(IntCast::FromFloat(_)) => true,
            CastKind::Int(IntCast::Zext | IntCast::Trunc)
            | CastKind::Float(FloatCast::FromInt(_) | FloatCast::Resize | FloatCast::Encoding) => {
                false
            }
        }
    }

    /// Returns the width of the float a conversion to an integer reads, as
    /// its instruction reads it, or `None` for any other conversion.
    pub(in crate::analysis::decompile) fn read_width(self) -> Option<u8> {
        match self {
            CastKind::Int(IntCast::FromFloat(w)) => Some(w.bits()),
            CastKind::Int(IntCast::Zext | IntCast::Trunc)
            | CastKind::Float(FloatCast::FromInt(_) | FloatCast::Resize | FloatCast::Encoding) => {
                None
            }
        }
    }
}

impl IntCast {
    /// Returns `e` converted to the integer type `ty` by this conversion.
    ///
    /// A float type names the integer of its width, so no integer
    /// conversion to a float is ever built.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `ty` - The integer type it converts to.
    pub(in crate::analysis::decompile) fn cast(self, e: Expr, ty: Ty) -> Expr {
        debug_assert!(
            !matches!(ty, Ty::F32 | Ty::F64),
            "an integer conversion to {ty:?}"
        );
        let ty = match ty {
            Ty::F32 => Ty::U32,
            Ty::F64 => Ty::U64,
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::U128 => ty,
        };
        Expr::Cast(Box::new(e), ty, CastKind::Int(self))
    }
}

impl FloatCast {
    /// Returns `e` converted to the float type `ty` by this conversion.
    ///
    /// An integer type names the float of its width, a `double` past 32
    /// bits, so no float conversion to an integer is ever built.
    ///
    /// # Arguments
    ///
    /// * `e` - The value.
    /// * `ty` - [`Ty::F32`] or [`Ty::F64`].
    pub(in crate::analysis::decompile) fn cast(self, e: Expr, ty: Ty) -> Expr {
        debug_assert!(
            matches!(ty, Ty::F32 | Ty::F64),
            "a float conversion to {ty:?}"
        );
        let ty = match ty {
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::F32 => Ty::F32,
            Ty::U64 | Ty::U128 | Ty::F64 => Ty::F64,
        };
        Expr::Cast(Box::new(e), ty, CastKind::Float(self))
    }
}

/// Returns the C signed integer type of `bits` bits.
///
/// # Arguments
///
/// * `bits` - Width in bits; rounded up to the next C type.
pub(in crate::analysis::decompile) fn signed_ty(bits: u8) -> &'static str {
    match bits {
        0..=8 => "int8_t",
        9..=16 => "int16_t",
        17..=32 => "int32_t",
        _ => "int64_t",
    }
}
