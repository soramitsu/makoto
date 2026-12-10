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
        Ty::MathInt => Ok(Dom::Math { nat: false }),
        Ty::MathNat => Ok(Dom::Math { nat: true }),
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
                if crate::types::int_ty(sfx) != *t {
                    return mismatch(env, &format!("a `{}` literal", sfx.as_str()));
                }
            }
            let v = pattern_int(*negative, lit).ok_or(())?;
            if v < BigInt::from(IntTy::min(*t)) || v > BigInt::from(IntTy::max(*t)) {
                env.err(codes::LITERAL_RANGE, p.span, format!("pattern `{v}` is out of the range of `{t}`"));
                return Err(());
            }
            Ok(Pat::Int(v))
        }
        (PatternKind::Int { negative, lit }, Dom::Math { nat }) => {
            if lit.suffix.is_some() {
                return mismatch(env, "a machine-integer literal");
            }
            let v = pattern_int(*negative, lit).ok_or(())?;
            if *nat && v < BigInt::from(0) {
                env.err(codes::LITERAL_RANGE, p.span, format!("pattern `{v}` is not a `nat`"));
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
        Dom::Int(t) => Some(1u128 << t.bits()),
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
