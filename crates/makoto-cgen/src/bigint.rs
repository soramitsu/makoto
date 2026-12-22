//! Operations on immutable arbitrary-precision integers, and who owns their magnitudes.
//!
//! `mk_big` is counted (`bigint.h`), but Core treats `BigInt` and `BigUint` as plain Copy
//! scalars and emits no `Drop` for them. The emitter therefore keeps one count for every C
//! slot that stores a big integer, in one of two ways:
//!
//! - A *managed* type has big integers inline and no Box, Vec, Shared, Mutex, Task or linear
//!   part, so Core never drops it. Its locals start as zero. Every store keeps the new value
//!   and releases the old one, and the single exit of the function releases every such local.
//! - Any other type that contains big integers is dropped by Core. Its glue also releases
//!   them, and a move transfers them.
//!
//! An argument passed by value is borrowed from the caller. A result belongs to the caller.
use crate::integer::Operation;
use crate::{bad_core, GenResult};
use makoto_base::Span;
use makoto_core::*;
use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;
use std::collections::BTreeMap;
use std::fmt::Write;

pub(crate) const PRELUDE: &str = include_str!("bigint.h");
/// Before the prelude in a unit whose magnitudes several threads can count.
pub(crate) const SHARED: &str = "#define MK_BIG_SHARED 1\n";

/// The C interface to `BigInt` and `BigUint` in the header of a library whose public
/// functions mention them (`kotowari/05-toolchain.md` 11.9). The caller qualifies the names.
pub(crate) const LIBRARY_HEADER: &str = r#"/* BigInt and BigUint. The value is small when p is null. Otherwise small is its sign, 1 or
 * -1, and p holds a magnitude that does not fit in int64_t. A zero-initialized object is 0.
 *
 * Every object owns one count of its magnitude, which any thread can release. A function
 * borrows the integers in its arguments, and its result belongs to the caller. An exclusive
 * argument is updated in place, releasing the integers it replaces. A BigUint argument must
 * not be negative. Running out of memory ends the process with a failure status. */
struct mk_big_value;
typedef struct { int64_t small; struct mk_big_value *p; } mk_big;
/* The integer whose magnitude has these n limbs, little-endian in base 2^64. */
mk_big mk_big_import(const uint64_t *limb, size_t n, int negative);
/* Store the low limbs of |x|, at most room of them. Returns the number that |x| has. */
size_t mk_big_export(mk_big x, uint64_t *limb, size_t room);
/* Another owned copy of x, and the end of an owned one. */
mk_big mk_big_share(mk_big x);
void mk_big_discard(mk_big x);
"#;

/// Definitions of the functions in [`LIBRARY_HEADER`] with their exported names.
const LIBRARY_FUNCTIONS: &str = r#"EXPORT mk_big NAME_import(const uint64_t *limb, size_t n, int negative) {
    struct mk_big_value *p = mk_big_new(n);
    if (n) memcpy(mk_big_room(p), limb, n * sizeof(uint64_t));
    return mk_big_finish(p, n, negative != 0);
}
EXPORT size_t NAME_export(mk_big x, uint64_t *limb, size_t room) {
    mk_big_view v;
    mk_big_open(&v, x);
    size_t n = (size_t)v.len < room ? (size_t)v.len : room;
    if (n) memcpy(limb, v.limb, n * sizeof(uint64_t));
    return (size_t)v.len;
}
EXPORT mk_big NAME_share(mk_big x) {
    mk_big_retain(x);
    return x;
}
EXPORT void NAME_discard(mk_big x) {
    mk_big_release(x);
}
"#;

pub(crate) fn library_functions(prefix: &str) -> String {
    LIBRARY_FUNCTIONS
        .replace("EXPORT", "__attribute__((visibility(\"default\")))")
        .replace("NAME", &format!("{prefix}big"))
}

fn any_part(program: &Program, ty: &Ty, visiting: &mut Vec<TypeId>, test: &impl Fn(&Ty) -> Option<bool>) -> bool {
    if let Some(answer) = test(ty) {
        return answer;
    }
    match ty {
        Ty::Option(t) | Ty::Mutex(t) => any_part(program, t, visiting, test),
        Ty::Array(t, n) => *n > 0 && any_part(program, t, visiting, test),
        Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => {
            // Only an ill-formed infinite type reaches itself here. Its layout is refused.
            if visiting.contains(id) {
                return false;
            }
            visiting.push(*id);
            let found = match program.types.get(id.index()) {
                Some(TypeDef::Struct(s)) => s.fields.iter().any(|f| any_part(program, &f.ty, visiting, test)),
                Some(TypeDef::Enum(e)) => e.payloads.iter().flatten().any(|t| any_part(program, t, visiting, test)),
                Some(TypeDef::Refine(r)) => any_part(program, &r.base, visiting, test),
                None => false,
            };
            visiting.pop();
            found
        }
        _ => false,
    }
}

/// Whether the storage of a `ty` value itself contains a big integer.
pub(crate) fn inline(program: &Program, ty: &Ty) -> bool {
    any_part(program, ty, &mut Vec::new(), &|t| match t {
        Ty::BigInt | Ty::BigUint => Some(true),
        Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Task(_) | Ty::Atomic(_) | Ty::Slice(_) => Some(false),
        _ => None,
    })
}

/// Whether the emitter, rather than Core's drops, releases the big integers of this type.
/// The complement within [`inline`] is the affine and linear types of `kotowari/03-core.md`
/// 6.2, which `makoto-front` elaborates.
pub(crate) fn managed(program: &Program, ty: &Ty) -> bool {
    inline(program, ty)
        && !any_part(program, ty, &mut Vec::new(), &|t| match t {
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => Some(true),
            Ty::Struct(id) => match program.types.get(id.index()) {
                Some(TypeDef::Struct(s)) if s.linear => Some(true),
                _ => None,
            },
            _ => None,
        })
}

/// The parameters whose slot needs its own count: one the body can overwrite, and every
/// managed one when an exclusive loan could reach the caller's copy.
pub(crate) fn kept_parameters(program: &Program, func: &Func, body: &Block) -> Vec<LocalId> {
    let candidates: Vec<LocalId> = func
        .params
        .iter()
        .filter(|p| p.mode == ParamMode::Value && managed(program, &func.locals[p.local.index()].ty))
        .map(|p| p.local)
        .collect();
    if candidates.is_empty() || func.params.iter().any(|p| p.mode == ParamMode::RefMut) {
        return candidates;
    }
    let mut written = Vec::new();
    let _ = crate::walk::walk(body, &mut |stmt, _| {
        match &stmt.kind {
            StmtKind::Let { dst, .. } | StmtKind::Spawn { dst, .. } => written.push(*dst),
            StmtKind::Assign { place, .. } => written.push(place.local),
            StmtKind::Call { dst, args, .. } | StmtKind::WithLock { dst, args, .. } => {
                written.extend(*dst);
                written.extend(args.iter().filter_map(|a| match a {
                    Arg::Mut(p) => Some(p.local),
                    _ => None,
                }));
            }
            StmtKind::Switch { arms, .. } => {
                for arm in arms {
                    match &arm.pattern {
                        Pattern::Some(bind) => written.extend(*bind),
                        Pattern::Bind { binds, .. } => written.extend(binds.iter().flatten()),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        Some(())
    });
    candidates.into_iter().filter(|p| written.contains(p)).collect()
}

/// The static magnitudes of the literals outside `int64_t`, by value.
#[derive(Default)]
pub(crate) struct Literals {
    indices: BTreeMap<BigInt, usize>,
    pub definitions: String,
}

impl Literals {
    /// The initializer of a literal. It is a C constant expression.
    pub fn initializer(&mut self, decimal: &str, span: Span) -> GenResult<String> {
        let value: BigInt = decimal.parse().map_err(|_| bad_core(span, "invalid integer constant"))?;
        if let Some(word) = value.to_i64() {
            let word = if word == i64::MIN { "INT64_MIN".to_owned() } else { format!("INT64_C({word})") };
            return Ok(format!("{{ .small = {word} }}"));
        }
        let (sign, limbs) = value.to_u64_digits();
        let next = self.indices.len();
        let magnitude = BigInt::from_biguint(Sign::Plus, value.magnitude().clone());
        let index = *self.indices.entry(magnitude).or_insert(next);
        if index == next {
            let out = &mut self.definitions;
            write!(out, "static const uint64_t mk_limbs{index}[{}] = {{", limbs.len()).expect("String write");
            for (i, limb) in limbs.iter().enumerate() {
                out.push_str(if i % 4 == 0 { "\n    " } else { " " });
                write!(out, "UINT64_C({limb}),").expect("String write");
            }
            writeln!(out, "\n}};\nstatic const struct mk_big_value mk_integer{index} = {{ 0, {}, mk_limbs{index} }};", limbs.len())
                .expect("String write");
        }
        let small = if sign == Sign::Minus { -1 } else { 1 };
        // Its count is zero, so nothing writes through the pointer.
        Ok(format!("{{ .small = {small}, .p = (struct mk_big_value *)&mk_integer{index} }}"))
    }

    pub fn value(&mut self, decimal: &str, span: Span) -> GenResult<String> {
        Ok(format!("(mk_big){}", self.initializer(decimal, span)?))
    }
}

/// What the operands of an operation become.
pub(crate) enum Outcome {
    /// An owned `mk_big`.
    Fresh(Operation),
    Scalar(Operation),
}

pub(crate) fn binary(op: BinOp, unsigned: bool, x: &str, y: &str) -> Option<Outcome> {
    use BinOp::*;
    let mut faults = Vec::new();
    let order = |test: &str| {
        Some(Outcome::Scalar(Operation { value: format!("(mk_big_cmp({x}, {y}) {test} 0)"), faults: vec![] }))
    };
    let value = match op {
        Add => format!("mk_big_add({x}, {y})"),
        Sub => {
            if unsigned {
                faults.push(("overflow", format!("mk_big_cmp({x}, {y}) < 0")));
            }
            format!("mk_big_sub({x}, {y})")
        }
        Mul => format!("mk_big_mul({x}, {y})"),
        Div | Rem => {
            faults.push(("div_zero", format!("mk_big_is_zero({y})")));
            if op == Div { format!("mk_big_div({x}, {y})") } else { format!("mk_big_rem({x}, {y})") }
        }
        BitAnd => format!("mk_big_and({x}, {y})"),
        BitOr => format!("mk_big_or({x}, {y})"),
        BitXor => format!("mk_big_xor({x}, {y})"),
        // The count is a u32, and every count is defined.
        Shl => format!("mk_big_shl({x}, {y})"),
        Shr => format!("mk_big_shr({x}, {y})"),
        Lt => return order("<"),
        Le => return order("<="),
        Gt => return order(">"),
        Ge => return order(">="),
        _ => return None,
    };
    Some(Outcome::Fresh(Operation { value, faults }))
}

/// The C carrier of a machine integer is unsigned, even for negative source values.
fn carrier(ty: IntTy) -> String {
    if ty.is_wide() {
        "mk_u128".to_owned()
    } else {
        format!("uint{}_t", ty.bits())
    }
}

/// The sign of a value of a signed machine type.
pub(crate) fn negative(from: IntTy, x: &str) -> String {
    format!("((({})({x}) >> {}) != 0)", carrier(from), from.bits() - 1)
}

pub(crate) fn widen(from: IntTy, x: &str) -> String {
    let word = carrier(from);
    let sign = if from.signed() { negative(from, x) } else { "0".to_owned() };
    // Negate in the unsigned carrier, including at the signed minimum.
    let abs = format!("({sign} ? ({word})(0 - ({word})({x})) : ({word})({x}))");
    let hi = if from.is_wide() {
        format!("(uint64_t)({abs} >> 64)")
    } else {
        "0".to_owned()
    };
    format!("mk_big_from_words({hi}, (uint64_t){abs}, {sign})")
}

pub(crate) fn narrow(to: IntTy, x: &str) -> Operation {
    let bits = to.bits();
    let magnitude = if to.is_wide() {
        format!("(((mk_u128)mk_big_high({x}) << 64) | mk_big_low({x}))")
    } else {
        format!("mk_big_low({x})")
    };
    let value = format!("(mk_big_negative({x}) ? 0 - {magnitude} : {magnitude})");
    Operation {
        value: if to.is_wide() {
            value
        } else {
            format!("((uint{bits}_t){value})")
        },
        faults: vec![(
            "overflow",
            format!("!mk_big_fits({x}, {bits}, {})", u8::from(to.signed())),
        )],
    }
}
