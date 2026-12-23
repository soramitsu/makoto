//! Lean values for validated, pure Copy Core. Local identifiers are indices, and
//! every literal is parsed before printing it. Checked arithmetic has the same
//! bits as wrapping arithmetic on the domain of the package's safety proof.
use crate::{
    BinOp, ConstVal, IntTy, LocalDecl, LocalId, Operand, Place, Program, Proj, Rvalue, Ty, TypeDef,
    TypeOrigin, UnOp,
};

/// Lean's tuple notation associates to the right. Zero and one component
/// products occur for both entire states and individual Core aggregates.
pub(super) fn tuple(xs: &[String]) -> String {
    match xs {
        [x] => x.clone(),
        _ => format!("({})", xs.join(", ")),
    }
}

pub(super) fn field(expr: &str, index: usize, len: usize) -> Option<String> {
    if index >= len {
        return None;
    }
    if len == 1 {
        return Some(expr.to_owned());
    }
    let last = if index + 1 == len { "" } else { ".1" };
    Some(format!("({expr}){}{last}", ".2".repeat(index)))
}

pub(super) fn product(xs: &[String]) -> String {
    match xs {
        [] => "Unit".into(),
        [x] => x.clone(),
        _ => format!("({})", xs.join(" × ")),
    }
}

// Small products reduce by projection in existing proofs. A long product
// exhausts Lean's elaborator stack even when passed through unchanged.
// Vector carries the same exact length and equality of every element.
const PRODUCT_CELLS: usize = 16;

pub(super) fn ty(p: &Program, t: &Ty) -> Option<String> {
    // A short chain of named record types can expand exponentially. Bound
    // expansion before allocating the term, including repeated array cells.
    fn render(p: &Program, t: &Ty, depth: usize, left: &mut usize) -> Option<String> {
        let depth = depth.checked_sub(1)?;
        *left = left.checked_sub(1)?;
        Some(match t {
            Ty::Unit => "Unit".into(),
            Ty::Bool => "Bool".into(),
            Ty::Int(t) => format!("BitVec {}", t.bits()),
            Ty::Refined(id) => {
                let TypeDef::Refine(r) = p.types.get(id.index())? else {
                    return None;
                };
                render(p, &r.base, depth, left)?
            }
            Ty::Option(t) => format!("(Option ({}))", render(p, t, depth, left)?),
            Ty::Array(t, n) => {
                let before = *left;
                let elem = render(p, t, depth, left)?;
                if *n as usize > PRODUCT_CELLS {
                    return Some(format!("(Vector ({elem}) {n})"));
                }
                let more = (before - *left).checked_mul(n.saturating_sub(1) as usize)?;
                *left = left.checked_sub(more)?;
                product(&vec![elem; *n as usize])
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = p.types.get(id.index())? else {
                    return None;
                };
                if !s.copy {
                    return None;
                }
                let mut fields = Vec::new();
                for f in &s.fields {
                    fields.push(render(p, &f.ty, depth, left)?);
                }
                product(&fields)
            }
            Ty::Enum(id) => {
                let TypeDef::Enum(e) = p.types.get(id.index())? else {
                    return None;
                };
                if e.variants.is_empty() || e.origin == Some(TypeOrigin::FnType) {
                    return None;
                }
                *left = left.checked_sub(e.variants.len())?;
                let mut variants = Vec::new();
                for k in 0..e.variants.len() {
                    let mut fields = Vec::new();
                    for t in e.payload(k as u32) {
                        fields.push(render(p, t, depth, left)?);
                    }
                    variants.push(product(&fields));
                }
                format!("({})", variants.join(" ⊕ "))
            }
            _ => return None,
        })
    }
    let mut budget = 65_536;
    render(p, t, 128, &mut budget)
}

/// Injection into a right-nested sum. Both constructors and switch patterns
/// use this spelling, even for a single-variant enum (just the payload).
pub(super) fn variant_pattern(index: usize, len: usize, payload: &str) -> Option<String> {
    if index >= len {
        return None;
    }
    let value = if index + 1 == len {
        payload.to_owned()
    } else {
        format!("(Sum.inl {payload})")
    };
    Some(format!(
        "{}{value}{}",
        "(Sum.inr ".repeat(index),
        ")".repeat(index)
    ))
}

pub(super) fn integer(value: &str, t: IntTy) -> Option<String> {
    let x = if t == IntTy::U128 {
        value.parse::<u128>().ok()?
    } else {
        let n = value.parse::<i128>().ok()?;
        if !t.contains(n) {
            return None;
        }
        (n as u128) & (u128::MAX >> (128 - t.bits()))
    };
    Some(format!("({x} : BitVec {})", t.bits()))
}

pub(super) fn operand_ty(locals: &[LocalDecl], o: &Operand) -> Option<Ty> {
    Some(match o {
        Operand::Copy(id) => locals.get(id.index())?.ty.clone(),
        Operand::Const(ConstVal::Unit) => Ty::Unit,
        Operand::Const(ConstVal::Bool(_)) => Ty::Bool,
        Operand::Const(ConstVal::Int { ty, .. }) => Ty::Int(*ty),
        Operand::Const(ConstVal::Bytes(_) | ConstVal::BigInt { .. }) | Operand::Move(_) => return None,
    })
}

pub(super) fn operand(o: &Operand) -> Option<String> {
    Some(match o {
        Operand::Copy(id) => format!("v{}", id.0),
        Operand::Const(ConstVal::Unit) => "()".into(),
        Operand::Const(ConstVal::Bool(b)) => b.to_string(),
        Operand::Const(ConstVal::Int { value, ty }) => integer(value, *ty)?,
        Operand::Const(ConstVal::Bytes(_) | ConstVal::BigInt { .. }) | Operand::Move(_) => return None,
    })
}

fn binary(
    p: &Program,
    locals: &[LocalDecl],
    op: BinOp,
    lhs: &Operand,
    rhs: &Operand,
) -> Option<String> {
    use BinOp::*;
    let (x, y) = (operand(lhs)?, operand(rhs)?);
    let signed = matches!(operand_ty(locals, lhs)?.base(p), Ty::Int(t) if t.signed());
    let infix = match op {
        Add | AddWrap => "+",
        Sub | SubWrap => "-",
        Mul | MulWrap => "*",
        Div if signed => return Some(format!("(BitVec.sdiv {x} {y})")),
        Rem if signed => return Some(format!("(BitVec.srem {x} {y})")),
        Div => "/",
        Rem => "%",
        Shl | ShlWrap => "<<<",
        Shr if signed => return Some(format!("(BitVec.sshiftRight' {x} {y})")),
        Shr => ">>>",
        BitAnd => "&&&",
        BitOr => "|||",
        BitXor => "^^^",
        Eq => "==",
        Ne => "!=",
        Lt | Gt | Le | Ge => {
            let strict = matches!(op, Lt | Gt);
            let (a, b) = if matches!(op, Gt | Ge) {
                (y, x)
            } else {
                (x, y)
            };
            if signed {
                let cmp = if strict { "slt" } else { "sle" };
                return Some(format!("(BitVec.{cmp} {a} {b})"));
            }
            let cmp = if strict { "<" } else { "≤" };
            return Some(format!("(decide ({a} {cmp} {b}))"));
        }
    };
    Some(format!("({x} {infix} {y})"))
}

fn components(xs: &[Operand]) -> Option<String> {
    Some(tuple(&xs.iter().map(operand).collect::<Option<Vec<_>>>()?))
}

// Lean elaborates an array literal as a chain of pushes. Even inside a
// Vector, a single large literal exhausts maxRecDepth. Keep the leaves
// short and give append both lengths so Lean needn't reduce the whole
// array to infer its size. The kernel still checks every cell and length.
fn vector_literal(fields: &[Operand]) -> Option<String> {
    const CHUNK: usize = 128;
    if fields.len() <= CHUNK {
        let xs = fields.iter().map(operand).collect::<Option<Vec<_>>>()?;
        return Some(format!("(#[{}].toVector)", xs.join(", ")));
    }
    let (left, right) = fields.split_at(fields.len() / 2);
    Some(format!(
        "(Vector.append (n := {}) (m := {}) {} {})",
        left.len(),
        right.len(),
        vector_literal(left)?,
        vector_literal(right)?,
    ))
}

pub(super) fn rvalue(p: &Program, locals: &[LocalDecl], rv: &Rvalue, dst: &Ty) -> Option<String> {
    Some(match rv {
        Rvalue::Use(x) | Rvalue::Coerce(x) => operand(x)?,
        Rvalue::Unary { op, arg } => {
            let symbol = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~~~",
            };
            format!("({symbol}{})", operand(arg)?)
        }
        Rvalue::Binary { op, lhs, rhs } => binary(p, locals, *op, lhs, rhs)?,
        Rvalue::Cast { arg, to, .. } => {
            let Ty::Int(from) = operand_ty(locals, arg)? else {
                return None;
            };
            let extend = if from.signed() {
                "signExtend"
            } else {
                "zeroExtend"
            };
            format!("(BitVec.{extend} {} {})", to.bits(), operand(arg)?)
        }
        Rvalue::Load(place) => load(p, locals, place)?,
        Rvalue::Len(place) => {
            let n = array_len(p, locals, place)?;
            integer(&n.to_string(), IntTy::Usize)?
        }
        Rvalue::Array(fields) if fields.len() > PRODUCT_CELLS => vector_literal(fields)?,
        Rvalue::Struct { fields, .. } | Rvalue::Array(fields) => components(fields)?,
        Rvalue::Repeat { elem, len } if *len as usize > PRODUCT_CELLS => {
            format!("(Vector.replicate {len} {})", operand(elem)?)
        }
        Rvalue::Repeat { elem, len } => {
            let n = u16::try_from(*len).ok()?;
            tuple(&vec![operand(elem)?; usize::from(n)])
        }
        Rvalue::Some(x) => format!("(Option.some {})", operand(x)?),
        Rvalue::None => format!("(Option.none : {})", ty(p, dst)?),
        Rvalue::Variant {
            ty: id,
            index,
            fields,
        } => {
            let TypeDef::Enum(e) = p.types.get(id.index())? else {
                return None;
            };
            let value = variant_pattern(*index as usize, e.variants.len(), &components(fields)?)?;
            format!("({value} : {})", ty(p, dst)?)
        }
        Rvalue::Tag(place) => {
            let (steps, t) = path(p, locals, place)?;
            let root = read(place.local, &steps)?;
            match t.base(p) {
                Ty::Option(_) => {
                    format!("(if Option.isSome {root} then (1 : BitVec 32) else (0 : BitVec 32))")
                }
                Ty::Enum(id) => {
                    let TypeDef::Enum(e) = p.types.get(id.index())? else {
                        return None;
                    };
                    let last = e.variants.len().checked_sub(1)?;
                    if last == 0 {
                        return integer("0", IntTy::U32);
                    }
                    let mut tag = String::new();
                    for k in 0..last {
                        tag.push_str(&format!("(Sum.elim (fun _ => ({k} : BitVec 32)) "));
                    }
                    tag.push_str(&format!(
                        "(fun _ => ({last} : BitVec 32)){}",
                        ")".repeat(last)
                    ));
                    format!("({tag} {root})")
                }
                _ => return None,
            }
        }
        Rvalue::Unbox(_) | Rvalue::Unpack(_) => return None,
    })
}

/// One lens in a checked place. In particular a projected mutable loan must
/// write back through the same path, retaining *all* other fields of the root.
enum Step<'a> {
    Field(usize, usize),
    Index(LocalId, usize),
    Some,
    Variant {
        index: usize,
        len: usize,
        ty: &'a Ty,
    },
}

fn path<'a>(
    p: &'a Program,
    locals: &'a [LocalDecl],
    place: &Place,
) -> Option<(Vec<Step<'a>>, &'a Ty)> {
    let mut t = &locals.get(place.local.index())?.ty;
    let mut steps = Vec::new();
    let mut projections = place.proj.iter();
    while let Some(proj) = projections.next() {
        match (proj, t.base(p)) {
            (Proj::Field(i), Ty::Struct(id)) => {
                let TypeDef::Struct(s) = p.types.get(id.index())? else {
                    return None;
                };
                t = &s.fields.get(*i as usize)?.ty;
                steps.push(Step::Field(*i as usize, s.fields.len()));
            }
            (Proj::Index(index), Ty::Array(elem, len)) => {
                let n = usize::try_from(*len).ok()?;
                if n == 0 || locals.get(index.index())?.ty != Ty::Int(IntTy::Usize) {
                    return None;
                }
                t = elem;
                steps.push(Step::Index(*index, n));
            }
            (Proj::Variant(1), Ty::Option(elem)) => {
                let Proj::Field(0) = projections.next()? else {
                    return None;
                };
                steps.push(Step::Some);
                t = elem;
            }
            (Proj::Variant(index), Ty::Enum(id)) => {
                let TypeDef::Enum(e) = p.types.get(id.index())? else {
                    return None;
                };
                let Proj::Field(i) = projections.next()? else {
                    return None;
                };
                let fields = e.payload(*index);
                steps.push(Step::Variant {
                    index: *index as usize,
                    len: e.variants.len(),
                    ty: t,
                });
                steps.push(Step::Field(*i as usize, fields.len()));
                t = fields.get(*i as usize)?;
            }
            _ => return None,
        }
    }
    Some((steps, t))
}

fn slots(n: usize) -> Vec<String> {
    (0..n).map(|i| format!("mktSlot{i}")).collect()
}

impl Step<'_> {
    /// BoundsCheck and VariantCheck dominate these accesses. The fallback
    /// branches simply totalize the Lean term outside that verified domain.
    fn get(&self, root: &str) -> Option<String> {
        Some(match *self {
            Self::Field(i, n) => field(root, i, n)?,
            Self::Index(id, n) if n > PRODUCT_CELLS => {
                format!("(Vector.getD {root} v{}.toNat default)", id.0)
            }
            Self::Index(id, n) => {
                let names = slots(n);
                let mut select = format!("(let {} := {root}; ", tuple(&names));
                for (i, name) in names.iter().enumerate() {
                    select.push_str(&format!(
                        "if v{} == ({i} : BitVec 64) then {name} else ",
                        id.0
                    ));
                }
                select.push_str("default)");
                select
            }
            Self::Some => format!("(Option.getD {root} default)"),
            Self::Variant { len: 1, .. } => root.to_owned(),
            Self::Variant { index, len, .. } => {
                let pattern = variant_pattern(index, len, "mktPayload")?;
                format!("(match {root} with | {pattern} => mktPayload | _ => default)")
            }
        })
    }

    fn put(&self, p: &Program, root: &str, value: &str) -> Option<String> {
        Some(match *self {
            Self::Field(_, 1) => value.to_owned(),
            Self::Index(id, n) if n > PRODUCT_CELLS => {
                format!("(Vector.setIfInBounds {root} v{}.toNat {value})", id.0)
            }
            Self::Field(i, n) => {
                let mut names = slots(n);
                names[i] = "_".into();
                let pattern = tuple(&names);
                names[i] = value.to_owned();
                format!("(let {pattern} := {root}; {})", tuple(&names))
            }
            Self::Index(id, n) => {
                let names = slots(n);
                let cells: Vec<_> = names
                    .iter()
                    .enumerate()
                    .map(|(i, name)| {
                        format!(
                            "(if v{} == ({i} : BitVec 64) then mktNew else {name})",
                            id.0
                        )
                    })
                    .collect();
                format!(
                    "(let mktNew := {value}; let {} := {root}; {})",
                    tuple(&names),
                    tuple(&cells)
                )
            }
            Self::Some => format!("(Option.some {value})"),
            Self::Variant { index, len, ty: t } => {
                format!("({} : {})", variant_pattern(index, len, value)?, ty(p, t)?)
            }
        })
    }
}

fn read(local: LocalId, steps: &[Step<'_>]) -> Option<String> {
    steps
        .iter()
        .try_fold(format!("v{}", local.0), |root, step| step.get(&root))
}

pub(super) fn load(p: &Program, locals: &[LocalDecl], place: &Place) -> Option<String> {
    read(place.local, &path(p, locals, place)?.0)
}

pub(super) fn array_len(p: &Program, locals: &[LocalDecl], place: &Place) -> Option<u32> {
    let (_, Ty::Array(_, n)) = path(p, locals, place)? else {
        return None;
    };
    Some(*n)
}

pub(super) fn store(
    p: &Program,
    locals: &[LocalDecl],
    place: &Place,
    value: &str,
) -> Option<String> {
    let (steps, _) = path(p, locals, place)?;
    let mut value = value.to_owned();
    for (i, step) in steps.iter().enumerate().rev() {
        let root = read(place.local, &steps[..i])?;
        value = step.put(p, &root, &value)?;
    }
    Some(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_bits_are_canonical_and_source_text_is_never_spliced() {
        assert_eq!(
            integer("-1", IntTy::I8).as_deref(),
            Some("(255 : BitVec 8)")
        );
        assert_eq!(
            integer(&u128::MAX.to_string(), IntTy::U128),
            Some(format!("({} : BitVec 128)", u128::MAX))
        );
        assert_eq!(integer("128", IntTy::I8), None);
        assert_eq!(integer("-1", IntTy::Usize), None);
        assert_eq!(integer("0)\n#check False", IntTy::U8), None);
    }

    #[test]
    fn empty_singleton_and_right_nested_products_have_matching_projections() {
        assert_eq!(tuple(&[]), "()");
        assert_eq!(product(&[]), "Unit");
        assert_eq!(field("v0", 0, 0), None);
        assert_eq!(tuple(&["v0".into()]), "v0");
        assert_eq!(field("v0", 0, 1).as_deref(), Some("v0"));
        assert_eq!(field("v0", 1, 3).as_deref(), Some("(v0).2.1"));
        assert_eq!(field("v0", 2, 3).as_deref(), Some("(v0).2.2"));
        assert_eq!(field("v0", 3, 3), None);
    }

    #[test]
    fn tags_keep_even_identical_empty_payloads_distinct() {
        assert_eq!(variant_pattern(0, 1, "()").as_deref(), Some("()"));
        assert_eq!(variant_pattern(0, 3, "()").as_deref(), Some("(Sum.inl ())"));
        assert_eq!(
            variant_pattern(1, 3, "()").as_deref(),
            Some("(Sum.inr (Sum.inl ()))")
        );
        assert_eq!(
            variant_pattern(2, 3, "()").as_deref(),
            Some("(Sum.inr (Sum.inr ()))")
        );
        assert_eq!(variant_pattern(3, 3, "()"), None);
    }
}
