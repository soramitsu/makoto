//! `match` patterns (ch. 01 §2.3): typing against the scrutinee, order (`_` only last),
//! duplicate and unreachable arms, and exhaustiveness over the scrutinee's base type.

use crate::codes;
use crate::consts::{pattern_int, CValue};
use crate::env::{Ctx, Def, Env};
use makoto_base::Span;
use makoto_core::{IntTy, Ty, TypeId};
use makoto_syntax::ast::{self, PatternKind, SomeBinding};
use num_bigint::BigInt;
use std::collections::BTreeSet;

/// A resolved pattern.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Pat {
    Wildcard,
    /// `Some(x)` (with the binder) or `Some(_)`.
    Some(Option<ast::Ident>),
    None,
    Variant(u32),
    Int(BigInt),
    Bool(bool),
}

type R<T> = Result<T, ()>;

/// The domain a scrutinee's base type gives its patterns.
enum Dom {
    Option,
    Bool,
    Enum(TypeId, usize),
    Int(IntTy),
    Math { nat: bool },
}

fn domain(env: &mut Env, scrut: &Ty, span: Span) -> R<Dom> {
    match env.strip(scrut) {
        Ty::Option(_) => Ok(Dom::Option),
        Ty::Bool => Ok(Dom::Bool),
        Ty::Enum(id) => {
            let n = env.enum_variants(id).len();
            Ok(Dom::Enum(id, n))
        }
        Ty::Int(t) => Ok(Dom::Int(t)),
        Ty::MathInt | Ty::BigInt => Ok(Dom::Math { nat: false }),
        Ty::MathNat | Ty::BigUint => Ok(Dom::Math { nat: true }),
        other => {
            let s = env.ty_str(&other);
            env.err(
                codes::BAD_PATTERN,
                span,
                format!("cannot `match` on a value of type `{s}` (only `Option`, enums, integers and Booleans)"),
            );
            Err(())
        }
    }
}

fn resolve_one(env: &mut Env, cx: Ctx, dom: &Dom, scrut: &Ty, p: &ast::Pattern) -> R<Pat> {
    let mismatch = |env: &mut Env, what: &str| {
        let s = env.ty_str(scrut);
        env.err(codes::BAD_PATTERN, p.span, format!("{what} does not fit a scrutinee of type `{s}`"));
        Err(())
    };
    match (&p.kind, dom) {
        (PatternKind::Wildcard, _) => Ok(Pat::Wildcard),
        (PatternKind::OptionSome(b), Dom::Option) => Ok(Pat::Some(match b {
            SomeBinding::Name(n) => Some(n.clone()),
            SomeBinding::Wildcard(_) => None,
            SomeBinding::Pattern(x) => return beyond_0_1(env, x, "nested patterns"),
        })),
        (PatternKind::OptionNone, Dom::Option) => Ok(Pat::None),
        (PatternKind::Bool(b), Dom::Bool) => Ok(Pat::Bool(*b)),
        (PatternKind::Variant { enum_name, variant }, Dom::Enum(id, _)) => {
            let path = ast::Path { prefix: None, name: enum_name.clone(), span: enum_name.span };
            let def = env.resolve_item(cx, &path)?;
            let t = match def {
                Def::Type(idx) => env.type_of_def(idx, enum_name.span)?,
                _ => {
                    env.err(codes::WRONG_KIND, enum_name.span, format!("`{}` is not an enum", enum_name.name));
                    return Err(());
                }
            };
            if t != Ty::Enum(*id) {
                return mismatch(env, &format!("a variant of `{}`", enum_name.name));
            }
            let vs = env.enum_variants(*id);
            match vs.iter().position(|v| *v == variant.name) {
                Some(i) => Ok(Pat::Variant(i as u32)),
                None => {
                    env.err(codes::UNKNOWN_MEMBER, variant.span, format!("enum `{}` has no variant `{}`", enum_name.name, variant.name));
                    Err(())
                }
            }
        }
        (PatternKind::Int { negative, lit }, Dom::Int(t)) => {
            if let Some(sfx) = lit.suffix {
                if crate::types::suffix_ty(sfx) != Ty::Int(*t) {
                    return mismatch(env, &format!("a `{}` literal", sfx.as_str()));
                }
            }
            let v = pattern_int(*negative, lit).ok_or(())?;
            if !t.contains_big(&v) {
                env.err(codes::LITERAL_RANGE, p.span, format!("pattern `{v}` is out of the range of `{t}`"));
                return Err(());
            }
            Ok(Pat::Int(v))
        }
        (PatternKind::Int { negative, lit }, Dom::Math { nat }) => {
            if let Some(sfx) = lit.suffix {
                if crate::types::suffix_ty(sfx) != env.strip(scrut) {
                    return mismatch(env, &format!("a `{}` literal", sfx.as_str()));
                }
            }
            let v = pattern_int(*negative, lit).ok_or(())?;
            if *nat && v < BigInt::from(0) {
                let s = env.ty_str(scrut);
                env.err(codes::LITERAL_RANGE, p.span, format!("pattern `{v}` is out of the range of `{s}`"));
                return Err(());
            }
            Ok(Pat::Int(v))
        }
        (PatternKind::OptionSome(_), _) => mismatch(env, "`Some(..)`"),
        (PatternKind::OptionNone, _) => mismatch(env, "`None`"),
        (PatternKind::Bool(_), _) => mismatch(env, "a Boolean literal"),
        (PatternKind::Variant { .. }, _) => mismatch(env, "an enum variant"),
        (PatternKind::Int { .. }, _) => mismatch(env, "an integer literal"),
        (PatternKind::Binding { .. }, _) => beyond_0_1(env, p, "binding patterns"),
        (PatternKind::TupleStruct { .. } | PatternKind::Struct { .. }, _) => beyond_0_1(env, p, "enums with payloads"),
        (PatternKind::Tuple(_), _) => beyond_0_1(env, p, "tuples"),
        (PatternKind::Or(_), _) => beyond_0_1(env, p, "or-patterns"),
        (PatternKind::Range { .. }, _) => beyond_0_1(env, p, "range patterns"),
    }
}

/// A pattern of the 0.2 syntax (ch. 01 §8.2), refused at load
/// (`makoto_syntax::profile::constructs_beyond_0_1`); never accepted here.
fn beyond_0_1<T>(env: &mut Env, p: &ast::Pattern, what: &str) -> R<T> {
    use makoto_syntax::codes::Unsupported as U;
    let (code, msg) = match &p.kind {
        PatternKind::TupleStruct { .. } | PatternKind::Struct { .. } => crate::beyond_0_1(U::EnumPayloads),
        PatternKind::Tuple(_) => crate::beyond_0_1(U::Tuples),
        _ => (codes::BAD_PATTERN, format!("not supported in 0.1: {what}")),
    };
    env.err(code, p.span, msg);
    Err(())
}

/// Resolve and check the patterns of one `match`. Returns them in arm order.
pub(crate) fn check_patterns(env: &mut Env, cx: Ctx, scrut: &Ty, pats: &[&ast::Pattern], span: Span) -> R<Vec<Pat>> {
    let dom = domain(env, scrut, span)?;
    if pats.is_empty() {
        env.err(codes::NON_EXHAUSTIVE, span, "a `match` needs at least one arm");
        return Err(());
    }
    let mut out = Vec::new();
    let mut ok = true;
    for p in pats {
        match resolve_one(env, cx, &dom, scrut, p) {
            Ok(x) => out.push(x),
            Err(()) => ok = false,
        }
    }
    if !ok {
        return Err(());
    }
    let size: Option<u128> = match &dom {
        Dom::Option | Dom::Bool => Some(2),
        Dom::Enum(_, n) => Some(*n as u128),
        // A 128-bit domain has more values than any list of arms.
        Dom::Int(t) => 1u128.checked_shl(t.bits()),
        Dom::Math { .. } => None,
    };
    let mut keys: BTreeSet<String> = BTreeSet::new();
    for (k, (pat, ast_p)) in out.iter().zip(pats).enumerate() {
        let full = size.is_some_and(|n| keys.len() as u128 >= n);
        if full {
            env.err(codes::BAD_PATTERN, ast_p.span, "unreachable arm: the earlier arms already cover every value");
            return Err(());
        }
        let key = match pat {
            Pat::Wildcard => {
                if k + 1 != out.len() {
                    env.err(codes::BAD_PATTERN, ast_p.span, "`_` is allowed only as the final arm");
                    return Err(());
                }
                continue;
            }
            Pat::Some(_) => "some".to_string(),
            Pat::None => "none".to_string(),
            Pat::Variant(i) => format!("v{i}"),
            Pat::Int(v) => v.to_string(),
            Pat::Bool(b) => b.to_string(),
        };
        if !keys.insert(key) {
            env.err(codes::BAD_PATTERN, ast_p.span, "this arm repeats an earlier pattern (unreachable arm)");
            return Err(());
        }
    }
    let wildcard = matches!(out.last(), Some(Pat::Wildcard));
    let full = size.is_some_and(|n| keys.len() as u128 >= n);
    if !wildcard && !full {
        let s = env.ty_str(scrut);
        env.err(codes::NON_EXHAUSTIVE, span, format!("non-exhaustive `match` on a value of type `{s}`: add the missing arms or a final `_` arm"));
        return Err(());
    }
    Ok(out)
}

/// Whether a pattern matches a closed value (constant evaluation).
pub(crate) fn const_matches(env: &mut Env, cx: Ctx, p: &ast::Pattern, v: &CValue) -> bool {
    match (&p.kind, v) {
        (PatternKind::Wildcard, _) => true,
        (PatternKind::OptionSome(_), CValue::Some(_)) => true,
        (PatternKind::OptionNone, CValue::None) => true,
        (PatternKind::Bool(a), CValue::Bool(b)) => a == b,
        (PatternKind::Int { negative, lit }, CValue::Int(n)) => pattern_int(*negative, lit).as_ref() == Some(n),
        (PatternKind::Variant { enum_name, variant }, CValue::Variant(i)) => {
            let path = ast::Path { prefix: None, name: enum_name.clone(), span: enum_name.span };
            env.quiet += 1;
            let r = match env.resolve_item(cx, &path) {
                Ok(Def::Type(idx)) => match env.type_of_def(idx, enum_name.span) {
                    Ok(Ty::Enum(id)) => env.enum_variants(id).iter().position(|x| *x == variant.name) == Some(*i as usize),
                    _ => false,
                },
                _ => false,
            };
            env.quiet -= 1;
            r
        }
        _ => false,
    }
}

// =============================================================================================
// [0.2] Patterns of the services profile (ch. 01 §8.4): bindings, payload variants, tuples and
// structs, or-patterns and inclusive integer ranges, nested to any depth. Exhaustiveness and
// reachability use the usefulness check of the pattern matrix (Maranget, "Warnings for pattern
// matching", 2007), with integer ranges split at the boundaries the patterns mention.

/// [0.2] A resolved pattern, typed against its scrutinee.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Pt {
    Wild,
    /// A binding of the whole sub-value (`x`, `mut x`, or a struct field shorthand).
    Bind { name: ast::Ident, mutable: bool },
    Bool(bool),
    Int(BigInt),
    /// `lo..=hi`, inclusive, `lo <= hi`.
    Range(BigInt, BigInt),
    /// Variant `index` of an enum, `Option` (`None` 0, `Some` 1) or `Result` (`Ok` 0, `Err`
    /// 1), one sub-pattern per payload field in declaration order.
    Variant { index: u32, fields: Vec<Pt> },
    /// A struct, tuple struct or tuple: one sub-pattern per field in declaration order.
    Fields(Vec<Pt>),
    /// Two or more alternatives; they bind nothing.
    Or(Vec<Pt>),
}

impl Pt {
    /// Whether the pattern matches every value of its type (no test is needed).
    pub fn irrefutable(&self) -> bool {
        match self {
            Pt::Wild | Pt::Bind { .. } => true,
            Pt::Fields(fs) => fs.iter().all(Pt::irrefutable),
            Pt::Or(alts) => alts.iter().any(Pt::irrefutable),
            Pt::Bool(_) | Pt::Int(_) | Pt::Range(..) | Pt::Variant { .. } => false,
        }
    }

    /// Whether the pattern binds a name anywhere.
    pub fn binds(&self) -> bool {
        match self {
            Pt::Bind { .. } => true,
            Pt::Variant { fields, .. } | Pt::Fields(fields) => fields.iter().any(Pt::binds),
            Pt::Or(alts) => alts.iter().any(Pt::binds),
            Pt::Wild | Pt::Bool(_) | Pt::Int(_) | Pt::Range(..) => false,
        }
    }
}

/// [0.2] How a type decomposes for matching.
#[derive(Clone, Debug)]
pub(crate) enum Shape {
    Bool,
    /// Integers from `lo` to `hi`. A side without an end is unbounded.
    Int(Option<BigInt>, Option<BigInt>),
    /// One field-type list per variant.
    Variants(Vec<Vec<Ty>>),
    /// One constructor with these field types.
    Fields(Vec<Ty>),
    /// No constructor patterns (arrays, slices, specification types): only `_` and bindings.
    Opaque,
}

fn within(v: &BigInt, lo: &Option<BigInt>, hi: &Option<BigInt>) -> bool {
    lo.as_ref().is_none_or(|lo| v >= lo) && hi.as_ref().is_none_or(|hi| v <= hi)
}

pub(crate) fn shape(env: &mut Env, ty: &Ty) -> Shape {
    match env.strip(ty) {
        Ty::Bool => Shape::Bool,
        Ty::Int(t) => Shape::Int(Some(t.min_big()), Some(t.max_big())),
        Ty::MathInt | Ty::BigInt => Shape::Int(None, None),
        Ty::MathNat | Ty::BigUint => Shape::Int(Some(BigInt::from(0)), None),
        Ty::Option(t) => Shape::Variants(vec![Vec::new(), vec![*t]]),
        Ty::Enum(id) => Shape::Variants(env.enum_variant_infos(id).into_iter().map(|v| v.fields.into_iter().map(|f| f.ty).collect()).collect()),
        Ty::Struct(id) => Shape::Fields(env.struct_fields(id).into_iter().map(|f| f.ty).collect()),
        _ => Shape::Opaque,
    }
}

/// [0.2] Resolve one pattern against type `ty`. `names` collects the bindings, which must be
/// distinct.
pub(crate) fn resolve_pt(env: &mut Env, cx: Ctx, ty: &Ty, p: &ast::Pattern, names: &mut BTreeSet<String>) -> R<Pt> {
    let mismatch = |env: &mut Env, what: &str| -> R<Pt> {
        let s = env.ty_str(ty);
        env.err(codes::PATTERN_TYPE_MISMATCH, p.span, format!("{what} does not fit a value of type `{s}`"));
        Err(())
    };
    let base = env.strip(ty);
    match &p.kind {
        PatternKind::Wildcard => Ok(Pt::Wild),
        PatternKind::Binding { mutable, name } => {
            if !names.insert(name.name.clone()) {
                env.err(codes::PATTERN_TYPE_MISMATCH, name.span, format!("`{}` is bound more than once in this pattern", name.name));
                return Err(());
            }
            Ok(Pt::Bind { name: name.clone(), mutable: mutable.is_some() })
        }
        PatternKind::Bool(b) => match base {
            Ty::Bool => Ok(Pt::Bool(*b)),
            _ => mismatch(env, "a Boolean literal"),
        },
        PatternKind::Int { negative, lit } => {
            let Shape::Int(lo, hi) = shape(env, ty) else { return mismatch(env, "an integer literal") };
            if let (Some(sfx), Ty::Int(_) | Ty::BigInt | Ty::BigUint) = (lit.suffix, &base) {
                if crate::types::suffix_ty(sfx) != base {
                    return mismatch(env, &format!("a `{}` literal", sfx.as_str()));
                }
            }
            let v = pattern_int(*negative, lit).ok_or(())?;
            if !within(&v, &lo, &hi) {
                let s = env.ty_str(ty);
                env.err(codes::LITERAL_RANGE, p.span, format!("pattern `{v}` is out of the range of `{s}`"));
                return Err(());
            }
            Ok(Pt::Int(v))
        }
        PatternKind::Range { lo, hi } => {
            let Shape::Int(min, max) = shape(env, ty) else { return mismatch(env, "a range pattern") };
            let a = pattern_int(lo.negative, &lo.lit).ok_or(())?;
            let b = pattern_int(hi.negative, &hi.lit).ok_or(())?;
            for (v, span) in [(&a, lo.span), (&b, hi.span)] {
                if !within(v, &min, &max) {
                    let s = env.ty_str(ty);
                    env.err(codes::LITERAL_RANGE, span, format!("range end `{v}` is out of the range of `{s}`"));
                    return Err(());
                }
            }
            if a > b {
                env.err(codes::PATTERN_TYPE_MISMATCH, p.span, format!("the range `{a}..={b}` is empty"));
                return Err(());
            }
            Ok(Pt::Range(a, b))
        }
        PatternKind::OptionNone => match base {
            Ty::Option(_) => Ok(Pt::Variant { index: 0, fields: Vec::new() }),
            _ => mismatch(env, "`None`"),
        },
        PatternKind::OptionSome(b) => {
            let Ty::Option(t) = base else { return mismatch(env, "`Some(..)`") };
            let sub = match b {
                SomeBinding::Name(n) => {
                    if !names.insert(n.name.clone()) {
                        env.err(codes::PATTERN_TYPE_MISMATCH, n.span, format!("`{}` is bound more than once in this pattern", n.name));
                        return Err(());
                    }
                    Pt::Bind { name: n.clone(), mutable: false }
                }
                SomeBinding::Wildcard(_) => Pt::Wild,
                SomeBinding::Pattern(x) => resolve_pt(env, cx, &t, x, names)?,
            };
            Ok(Pt::Variant { index: 1, fields: vec![sub] })
        }
        PatternKind::Variant { enum_name, variant } => {
            let (id, index) = resolve_variant_path(env, cx, Some(enum_name), variant)?;
            if base != Ty::Enum(id) {
                return mismatch(env, &format!("a variant of `{}`", enum_name.name));
            }
            let vs = env.enum_variant_infos(id);
            if !vs[index as usize].fields.is_empty() {
                env.err(
                    codes::PATTERN_TYPE_MISMATCH,
                    p.span,
                    format!("variant `{}::{}` has a payload: match it with `{}::{}(..)` or `{{ .. }}`", enum_name.name, variant.name, enum_name.name, variant.name),
                );
                return Err(());
            }
            Ok(Pt::Variant { index, fields: Vec::new() })
        }
        PatternKind::TupleStruct { path, elems } => {
            let (index, tys, what) = match constructor_of(env, cx, &base, path, p.span)? {
                Some(x) => x,
                None => return mismatch(env, &format!("`{}(..)`", path_text(path))),
            };
            if let (None, Ty::Struct(id)) = (index, &base) {
                let fields = env.struct_fields(*id);
                if !fields.first().is_some_and(|f| f.name == "0") {
                    return mismatch(env, &format!("`{}(..)`", path_text(path)));
                }
                if env.struct_module(*id) != cx.module && fields.iter().any(|f| !f.public) {
                    env.err(codes::PRIVATE_FIELD, p.span, format!("{what} has private fields and cannot be destructured outside its module"));
                    return Err(());
                }
            }
            if elems.len() != tys.len() {
                env.err(
                    codes::PATTERN_TYPE_MISMATCH,
                    p.span,
                    format!("{what} has {} field{}, the pattern {}", tys.len(), if tys.len() == 1 { "" } else { "s" }, elems.len()),
                );
                return Err(());
            }
            let mut fields = Vec::new();
            for (t, e) in tys.iter().zip(elems) {
                fields.push(resolve_pt(env, cx, t, e, names)?);
            }
            Ok(match index {
                Some(index) => Pt::Variant { index, fields },
                None => Pt::Fields(fields),
            })
        }
        PatternKind::Struct { path, fields, rest } => {
            let Some((index, _, what)) = constructor_of(env, cx, &base, path, p.span)? else {
                return mismatch(env, &format!("`{} {{ .. }}`", path_text(path)));
            };
            let infos = match (index, &base) {
                (Some(k), Ty::Enum(id)) => env.enum_variant_infos(*id).swap_remove(k as usize).fields,
                (None, Ty::Struct(id)) => env.struct_fields(*id),
                _ => Vec::new(),
            };
            if let (None, Ty::Struct(id)) = (index, &base) {
                if env.struct_module(*id) != cx.module {
                    if let Some(f) = infos.iter().find(|f| !f.public) {
                        let n = env.type_name(*id);
                        env.err(codes::PRIVATE_FIELD, p.span, format!("field `{}` of `{n}` is private to its module", f.name));
                        return Err(());
                    }
                }
            }
            let mut subs: Vec<Option<Pt>> = vec![None; infos.len()];
            for fp in fields {
                let Some(k) = infos.iter().position(|f| f.name == fp.name.name) else {
                    env.err(codes::UNKNOWN_MEMBER, fp.name.span, format!("{what} has no field `{}`", fp.name.name));
                    return Err(());
                };
                if subs[k].is_some() {
                    env.err(codes::PATTERN_TYPE_MISMATCH, fp.name.span, format!("field `{}` is matched twice", fp.name.name));
                    return Err(());
                }
                let sub = match &fp.pattern {
                    Some(x) => resolve_pt(env, cx, &infos[k].ty, x, names)?,
                    None => {
                        if !names.insert(fp.name.name.clone()) {
                            env.err(codes::PATTERN_TYPE_MISMATCH, fp.name.span, format!("`{}` is bound more than once in this pattern", fp.name.name));
                            return Err(());
                        }
                        Pt::Bind { name: fp.name.clone(), mutable: false }
                    }
                };
                subs[k] = Some(sub);
            }
            if !rest {
                if let Some(k) = subs.iter().position(Option::is_none) {
                    env.err(codes::PATTERN_TYPE_MISMATCH, p.span, format!("the pattern does not mention field `{}` of {what}; add it or `..`", infos[k].name));
                    return Err(());
                }
            }
            let fields: Vec<Pt> = subs.into_iter().map(|x| x.unwrap_or(Pt::Wild)).collect();
            Ok(match index {
                Some(index) => Pt::Variant { index, fields },
                None => Pt::Fields(fields),
            })
        }
        PatternKind::Tuple(elems) => {
            let tys = match &base {
                Ty::Struct(id) if env.is_tuple(&base) => env.struct_fields(*id).into_iter().map(|f| f.ty).collect::<Vec<_>>(),
                _ => return mismatch(env, "a tuple pattern"),
            };
            if tys.len() != elems.len() {
                env.err(codes::PATTERN_TYPE_MISMATCH, p.span, format!("a tuple of {} elements is matched by a pattern of {}", tys.len(), elems.len()));
                return Err(());
            }
            let mut fields = Vec::new();
            for (t, e) in tys.iter().zip(elems) {
                fields.push(resolve_pt(env, cx, t, e, names)?);
            }
            Ok(Pt::Fields(fields))
        }
        PatternKind::Or(alts) => {
            let mut out = Vec::new();
            for a in alts {
                let mut inner = BTreeSet::new();
                let x = resolve_pt(env, cx, ty, a, &mut inner)?;
                if x.binds() {
                    env.err(codes::PATTERN_TYPE_MISMATCH, a.span, "the alternatives of an or-pattern bind nothing (ch. 01 §8.4); use `_`");
                    return Err(());
                }
                out.push(x);
            }
            Ok(Pt::Or(out))
        }
    }
}

fn path_text(p: &ast::Path) -> String {
    match &p.prefix {
        Some(m) => format!("{}::{}", m.name, p.name.name),
        None => p.name.name.clone(),
    }
}

/// `E::V` (or `Self::V` inside an `impl` of `E`): the enum and the variant index.
pub(crate) fn resolve_variant_path(env: &mut Env, cx: Ctx, prefix: Option<&ast::Ident>, variant: &ast::Ident) -> R<(TypeId, u32)> {
    let Some(prefix) = prefix else {
        env.err(codes::UNKNOWN_NAME, variant.span, format!("`{}` is not a variant: write `Enum::{}`", variant.name, variant.name));
        return Err(());
    };
    let t = if prefix.name == "Self" {
        env.impl_self_ty(cx)
    } else {
        let path = ast::Path { prefix: None, name: prefix.clone(), span: prefix.span };
        match env.resolve_item(cx, &path)? {
            Def::Type(idx) => Some(env.type_of_def(idx, prefix.span)?),
            _ => None,
        }
    };
    let Some(Ty::Enum(id)) = t else {
        env.err(codes::WRONG_KIND, prefix.span, format!("`{}` is not an enum", prefix.name));
        return Err(());
    };
    match env.enum_variants(id).iter().position(|v| *v == variant.name) {
        Some(i) => Ok((id, i as u32)),
        None => {
            env.err(codes::UNKNOWN_MEMBER, variant.span, format!("enum `{}` has no variant `{}`", prefix.name, variant.name));
            Err(())
        }
    }
}

/// The constructor a pattern path names at scrutinee type `base`: `Ok`/`Err` of a `Result`,
/// `E::V` of an enum, or a struct or tuple struct `S`. `Some((variant, field types, what))`
/// (`variant` is `None` for a struct); `None` if the path names a constructor of another type.
fn constructor_of(env: &mut Env, cx: Ctx, base: &Ty, path: &ast::Path, span: Span) -> R<Option<(Option<u32>, Vec<Ty>, String)>> {
    if path.prefix.is_none() && (path.name.name == "Ok" || path.name.name == "Err") {
        let k = u32::from(path.name.name == "Err");
        return Ok(env.result_parts(base).map(|(a, b)| (Some(k), vec![if k == 0 { a } else { b }], format!("`{}`", path.name.name))));
    }
    if path.prefix.as_ref().is_some_and(|m| !env.is_module(&m.name)) {
        let (id, k) = resolve_variant_path(env, cx, path.prefix.as_ref(), &path.name)?;
        if *base != Ty::Enum(id) {
            return Ok(None);
        }
        let v = env.enum_variant_infos(id).swap_remove(k as usize);
        let what = format!("variant `{}`", path_text(path));
        return Ok(Some((Some(k), v.fields.into_iter().map(|f| f.ty).collect(), what)));
    }
    let t = if path.prefix.is_none() && path.name.name == "Self" {
        env.impl_self_ty(cx)
    } else {
        match env.resolve_item(cx, path)? {
            Def::Type(idx) => Some(env.type_of_def(idx, span)?),
            _ => None,
        }
    };
    match t {
        Some(Ty::Struct(id)) if *base == Ty::Struct(id) => {
            let fs = env.struct_fields(id);
            Ok(Some((None, fs.into_iter().map(|f| f.ty).collect(), format!("struct `{}`", path_text(path)))))
        }
        Some(_) => Ok(None),
        None => {
            env.err(codes::WRONG_KIND, path.span, format!("`{}` is not a struct, variant, `Ok` or `Err`", path_text(path)));
            Err(())
        }
    }
}

/// [0.2] Resolve and check the patterns of one `match` (or `if let`, `while let`, `let … else`
/// when `refutable_ok`): each arm reachable (`E0521`), and, unless `refutable_ok`, the arms
/// exhaustive (`E0520`). Returns the patterns in arm order.
pub(crate) fn check_match(env: &mut Env, cx: Ctx, scrut: &Ty, pats: &[&ast::Pattern], span: Span, refutable_ok: bool) -> R<Vec<Pt>> {
    let mut out = Vec::new();
    let mut ok = true;
    for p in pats {
        let mut names = BTreeSet::new();
        match resolve_pt(env, cx, scrut, p, &mut names) {
            Ok(x) => out.push(x),
            Err(()) => ok = false,
        }
    }
    if !ok {
        return Err(());
    }
    let tys = vec![scrut.clone()];
    let mut rows: Vec<Vec<Pt>> = Vec::new();
    for (pat, ast_p) in out.iter().zip(pats) {
        if !useful(env, &rows, std::slice::from_ref(pat), &tys) {
            env.err(codes::UNREACHABLE_PATTERN, ast_p.span, "unreachable pattern: the earlier arms already match every value it matches");
            return Err(());
        }
        rows.push(vec![pat.clone()]);
    }
    if !refutable_ok {
        if let Some(w) = witness(env, &rows, &tys) {
            let s = env.ty_str(scrut);
            env.err(
                codes::NON_EXHAUSTIVE_PATTERNS,
                span,
                format!("non-exhaustive patterns on a value of type `{s}`: `{w}` is not matched (add an arm, or a final `_` arm)"),
            );
            return Err(());
        }
    }
    Ok(out)
}

fn is_wild(p: &Pt) -> bool {
    matches!(p, Pt::Wild | Pt::Bind { .. })
}

/// Rows whose first pattern is an or-pattern, one row per alternative.
fn expand(rows: &[Vec<Pt>]) -> Vec<Vec<Pt>> {
    let mut out = Vec::new();
    for r in rows {
        match r.first() {
            Some(Pt::Or(alts)) => {
                let alt_rows: Vec<Vec<Pt>> = alts
                    .iter()
                    .map(|a| {
                        let mut x = r.clone();
                        x[0] = a.clone();
                        x
                    })
                    .collect();
                out.extend(expand(&alt_rows));
            }
            _ => out.push(r.clone()),
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Ctor {
    Bool(bool),
    /// As in [`Shape::Int`].
    Range(Option<BigInt>, Option<BigInt>),
    Variant(u32),
    Single,
}

pub(crate) fn ctor_tys(sh: &Shape, c: &Ctor) -> Vec<Ty> {
    match (sh, c) {
        (Shape::Variants(vs), Ctor::Variant(k)) => vs[*k as usize].clone(),
        (Shape::Fields(fs), Ctor::Single) => fs.clone(),
        _ => Vec::new(),
    }
}

/// The integer segments of `lo..=hi` cut at the ends of the head ranges, so that each segment
/// lies wholly inside or wholly outside every head.
fn segments(lo: Option<&BigInt>, hi: Option<&BigInt>, heads: &[&Pt]) -> Vec<Ctor> {
    let mut cuts = BTreeSet::new();
    let inside = |c: &BigInt| lo.is_none_or(|lo| c > lo) && hi.is_none_or(|hi| c <= hi);
    for h in heads {
        let (a, b) = match h {
            Pt::Int(v) => (v.clone(), v.clone()),
            Pt::Range(a, b) => (a.clone(), b.clone()),
            _ => continue,
        };
        cuts.extend([a, b + 1].into_iter().filter(inside));
    }
    let mut out = Vec::new();
    let mut start = lo.cloned();
    for c in cuts {
        out.push(Ctor::Range(start, Some(&c - 1)));
        start = Some(c);
    }
    out.push(Ctor::Range(start, hi.cloned()));
    out
}

fn covers(p: &Pt, c: &Ctor) -> bool {
    match (p, c) {
        (Pt::Wild | Pt::Bind { .. }, _) => true,
        (Pt::Bool(a), Ctor::Bool(b)) => a == b,
        (Pt::Int(v), Ctor::Range(Some(a), Some(b))) => v <= a && b <= v,
        (Pt::Range(x, y), Ctor::Range(Some(a), Some(b))) => x <= a && b <= y,
        (Pt::Variant { index, .. }, Ctor::Variant(k)) => index == k,
        (Pt::Fields(_), Ctor::Single) => true,
        (Pt::Or(alts), c) => alts.iter().any(|a| covers(a, c)),
        _ => false,
    }
}

/// The constructors to try for the first column: those of `head` (split for integers), or
/// all of the type's when `head` is `None` (a wildcard).
pub(crate) fn ctors_for(sh: &Shape, heads: &[&Pt], head: Option<&Pt>) -> Vec<Ctor> {
    match (sh, head) {
        (Shape::Bool, None) => vec![Ctor::Bool(false), Ctor::Bool(true)],
        (Shape::Int(lo, hi), None) => segments(lo.as_ref(), hi.as_ref(), heads),
        (Shape::Variants(vs), None) => (0..vs.len() as u32).map(Ctor::Variant).collect(),
        (Shape::Fields(_), None) => vec![Ctor::Single],
        (Shape::Opaque, None) => Vec::new(),
        (_, Some(Pt::Bool(b))) => vec![Ctor::Bool(*b)],
        (_, Some(Pt::Int(v))) => vec![Ctor::Range(Some(v.clone()), Some(v.clone()))],
        (_, Some(Pt::Range(a, b))) => segments(Some(a), Some(b), heads),
        (_, Some(Pt::Variant { index, .. })) => vec![Ctor::Variant(*index)],
        (_, Some(Pt::Fields(_))) => vec![Ctor::Single],
        (_, Some(_)) => Vec::new(),
    }
}

pub(crate) fn specialize(row: &[Pt], c: &Ctor, n: usize) -> Option<Vec<Pt>> {
    let mut out = match (&row[0], c) {
        (Pt::Wild | Pt::Bind { .. }, _) => vec![Pt::Wild; n],
        (Pt::Variant { index, fields }, Ctor::Variant(k)) if index == k => fields.clone(),
        (Pt::Fields(fs), Ctor::Single) => fs.clone(),
        (p @ (Pt::Bool(_) | Pt::Int(_) | Pt::Range(..)), c) if covers(p, c) => Vec::new(),
        _ => return None,
    };
    out.extend_from_slice(&row[1..]);
    Some(out)
}

/// Whether row `q` matches some value that no row of `rows` matches.
fn useful(env: &mut Env, rows: &[Vec<Pt>], q: &[Pt], tys: &[Ty]) -> bool {
    let Some(head) = q.first() else { return rows.is_empty() };
    if let Pt::Or(alts) = head {
        return alts.iter().any(|a| {
            let mut x = q.to_vec();
            x[0] = a.clone();
            useful(env, rows, &x, tys)
        });
    }
    let rows = expand(rows);
    let sh = shape(env, &tys[0]);
    let heads: Vec<&Pt> = rows.iter().map(|r| &r[0]).filter(|p| !is_wild(p)).collect();
    let spec = |env: &mut Env, c: &Ctor| -> bool {
        let sub = ctor_tys(&sh, c);
        let n = sub.len();
        let rs: Vec<Vec<Pt>> = rows.iter().filter_map(|r| specialize(r, c, n)).collect();
        let Some(q2) = specialize(q, c, n) else { return false };
        let mut t2 = sub;
        t2.extend_from_slice(&tys[1..]);
        useful(env, &rs, &q2, &t2)
    };
    if is_wild(head) {
        let all = ctors_for(&sh, &heads, None);
        let complete = !all.is_empty() && all.iter().all(|c| heads.iter().any(|h| covers(h, c)));
        if complete {
            all.iter().any(|c| spec(env, c))
        } else {
            let def: Vec<Vec<Pt>> = rows.iter().filter(|r| is_wild(&r[0])).map(|r| r[1..].to_vec()).collect();
            useful(env, &def, &q[1..], &tys[1..])
        }
    } else {
        ctors_for(&sh, &heads, Some(head)).iter().any(|c| spec(env, c))
    }
}

/// A value, written as a pattern, that no row matches (`None` if the rows are exhaustive).
fn witness(env: &mut Env, rows: &[Vec<Pt>], tys: &[Ty]) -> Option<String> {
    let q = vec![Pt::Wild; tys.len()];
    if !useful(env, rows, &q, tys) {
        return None;
    }
    Some(witness_rec(env, &expand(rows), tys).into_iter().next().unwrap_or_else(|| "_".into()))
}

/// One unmatched value per column, as pattern text (rows are known not to be exhaustive).
fn witness_rec(env: &mut Env, rows: &[Vec<Pt>], tys: &[Ty]) -> Vec<String> {
    let Some(ty) = tys.first() else { return Vec::new() };
    let rows = expand(rows);
    let sh = shape(env, ty);
    let heads: Vec<&Pt> = rows.iter().map(|r| &r[0]).filter(|p| !is_wild(p)).collect();
    for c in ctors_for(&sh, &heads, None) {
        let sub = ctor_tys(&sh, &c);
        let n = sub.len();
        let rs: Vec<Vec<Pt>> = rows.iter().filter_map(|r| specialize(r, &c, n)).collect();
        let mut t2 = sub.clone();
        t2.extend_from_slice(&tys[1..]);
        let q = vec![Pt::Wild; t2.len()];
        if useful(env, &rs, &q, &t2) {
            let mut w = witness_rec(env, &rs, &t2);
            let rest = w.split_off(n.min(w.len()));
            let mut out = vec![ctor_text(env, ty, &c, &w)];
            out.extend(rest);
            return out;
        }
    }
    // The first column is incomplete: a value outside every head.
    let def: Vec<Vec<Pt>> = rows.iter().filter(|r| is_wild(&r[0])).map(|r| r[1..].to_vec()).collect();
    let mut out = vec!["_".to_string()];
    out.extend(witness_rec(env, &def, &tys[1..]));
    out
}

fn ctor_text(env: &mut Env, ty: &Ty, c: &Ctor, fields: &[String]) -> String {
    let args = |fs: &[String]| fs.join(", ");
    match (env.strip(ty), c) {
        (_, Ctor::Bool(b)) => b.to_string(),
        (_, Ctor::Range(a, b)) => a.as_ref().or(b.as_ref()).map_or("_".into(), ToString::to_string),
        (Ty::Option(_), Ctor::Variant(0)) => "None".into(),
        (Ty::Option(_), Ctor::Variant(_)) => format!("Some({})", args(fields)),
        (t @ Ty::Enum(id), Ctor::Variant(k)) => {
            let vs = env.enum_variant_infos(id);
            let v = &vs[*k as usize];
            let head = if env.result_parts(&t).is_some() { v.name.clone() } else { format!("{}::{}", env.ty_str(&t).rsplit("::").next().unwrap_or_default(), v.name) };
            if v.fields.is_empty() {
                head
            } else {
                format!("{head}({})", args(fields))
            }
        }
        (t, Ctor::Single) if env.is_tuple(&t) => format!("({})", args(fields)),
        (t, Ctor::Single) => format!("{} {{ .. }}", env.ty_str(&t)),
        _ => "_".into(),
    }
}
