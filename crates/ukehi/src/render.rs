//! Rendering of Core types, specification expressions and executable operations into the
//! logic (appendix A1 §3–§7).

use crate::names::{self, shape, R};
use crate::term::*;
use makoto_base::Span;
use makoto_core::*;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) mod recursive;

// -------------------------------------------------------------------------------------------
// Types

pub(crate) fn struct_def(p: &Program, id: TypeId, span: Span) -> R<&StructDef> {
    match p.types.get(id.index()) {
        Some(TypeDef::Struct(s)) => Ok(s),
        _ => Err(shape(span, format!("type #{} is not a struct", id.0))),
    }
}

pub(crate) fn enum_def(p: &Program, id: TypeId, span: Span) -> R<&EnumDef> {
    match p.types.get(id.index()) {
        Some(TypeDef::Enum(e)) => Ok(e),
        _ => Err(shape(span, format!("type #{} is not an enum", id.0))),
    }
}

pub(crate) fn refine_def(p: &Program, id: TypeId, span: Span) -> R<&RefineDef> {
    match p.types.get(id.index()) {
        Some(TypeDef::Refine(r)) => Ok(r),
        _ => Err(shape(span, format!("type #{} is not a refinement", id.0))),
    }
}

fn named(p: &Program, id: TypeId, span: Span) -> R<Carrier> {
    let (n, origin) = match p.types.get(id.index()) {
        Some(TypeDef::Struct(s)) => (&s.name, s.origin),
        Some(TypeDef::Enum(e)) => (&e.name, e.origin),
        _ => return Err(shape(span, format!("type #{} is not a struct or enum", id.0))),
    };
    Ok(Carrier::Named {
        module: names::ident(&n.module, "module", span)?.to_string(),
        name: names::type_component(&n.name, origin, span)?,
    })
}

/// The carrier ⟦T⟧ (A1 §3).
pub(crate) fn carrier(p: &Program, t: &Ty, span: Span) -> R<Carrier> {
    Ok(match t {
        Ty::Unit => Carrier::Unit,
        Ty::Bool => Carrier::Bool,
        Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => Carrier::Int,
        Ty::Refined(id) => carrier(p, &refine_def(p, *id, span)?.base, span)?,
        Ty::Enum(id) | Ty::Struct(id) => named(p, *id, span)?,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) => Carrier::List(Box::new(carrier(p, e, span)?)),
        Ty::Option(e) => Carrier::Option(Box::new(carrier(p, e, span)?)),
        // [0.2] A1 §11.1: `Box` and `Shared` are erased, `Vec` is the prelude structure, and
        // the cell and task handles carry no logical content.
        Ty::Box(e) | Ty::Shared(e) => carrier(p, e, span)?,
        Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => Carrier::Unit,
        Ty::Vec(e) => Carrier::Vector(Box::new(carrier(p, e, span)?)),
        Ty::MathMap(k, v) => Carrier::Map(Box::new(carrier(p, k, span)?), Box::new(carrier(p, v, span)?)),
        Ty::MathSet(el) => Carrier::Set(Box::new(carrier(p, el, span)?)),
    })
}

/// Operations on sequences view a vector's elements. A vector itself also carries a
/// capacity, which cannot be discarded when copying or updating the whole value.
pub(crate) fn elements(p: &Program, ty: &Ty, value: Term) -> Term {
    if matches!(ty.base(p), Ty::Vec(_)) { Term::Proj(Box::new(value), "elems".into()) } else { value }
}

/// Explicit type arguments also disambiguate a standalone empty collection.
fn empty_collection(p: &Program, ty: &Ty, span: Span) -> R<Term> {
    let arg = |t| carrier(p, t, span).map(Term::Type);
    Ok(match ty {
        Ty::MathMap(k, v) => app(Term::Const("@Makoto.V2.Map.empty"), vec![arg(k)?, arg(v)?]),
        Ty::MathSet(t) => app1("@Makoto.V2.Set.empty", arg(t)?),
        _ => return Err(shape(span, "empty collection with a non-collection type")),
    })
}

/// Whether a value of this type is rendered as a Lean `Bool` (base `bool`).
pub(crate) fn is_bool(p: &Program, t: &Ty) -> bool {
    matches!(t.base(p), Ty::Bool)
}

pub(crate) fn field_name(p: &Program, sid: TypeId, i: u32, span: Span) -> R<(String, Ty)> {
    let s = struct_def(p, sid, span)?;
    let f = s.fields.get(i as usize).ok_or_else(|| shape(span, format!("struct field #{i} does not exist")))?;
    Ok((format!("f_{}", names::field_component(s, i as usize, span)?), f.ty.clone()))
}

pub(crate) fn variant_term(p: &Program, eid: TypeId, i: u32, span: Span) -> R<Term> {
    let e = enum_def(p, eid, span)?;
    let v = e.variants.get(i as usize).ok_or_else(|| shape(span, format!("enum variant #{i} does not exist")))?;
    Ok(Term::Ctor {
        module: names::ident(&e.name.module, "module", span)?.to_string(),
        ty: names::type_component(&e.name.name, e.origin, span)?,
        variant: names::ident(v, "variant", span)?.to_string(),
    })
}

pub(crate) fn variant_pat(p: &Program, eid: TypeId, i: u32, span: Span) -> R<Pat> {
    match variant_term(p, eid, i, span)? {
        Term::Ctor { module, ty, variant } => Ok(Pat::Ctor { module, ty, variant }),
        _ => unreachable!("variant_term returns a constructor"),
    }
}

/// [0.2] The value `v_k(args…)` of variant `k` of an enum (A1 §11.1): the constructor itself
/// for a variant without payload.
pub(crate) fn variant_value(p: &Program, eid: TypeId, k: u32, args: Vec<Term>, span: Span) -> R<Term> {
    let c = variant_term(p, eid, k, span)?;
    let e = enum_def(p, eid, span)?;
    if e.payload(k).len() != args.len() {
        return Err(shape(span, "enum variant with the wrong number of payload fields"));
    }
    Ok(if args.is_empty() { c } else { app(c, args) })
}

/// A helper name, leaked once per distinct spelling so that it can be a [`Term::Const`].
fn intern(name: String) -> &'static str {
    static NAMES: std::sync::Mutex<BTreeSet<&'static str>> = std::sync::Mutex::new(BTreeSet::new());
    let mut set = NAMES.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(n) = set.get(name.as_str()) {
        return n;
    }
    let n: &'static str = Box::leak(name.into_boxed_str());
    set.insert(n);
    n
}

/// `MakotoPkg.m_<module>.tag_<E>` (A1 §11.2).
pub(crate) fn tag_helper(p: &Program, eid: TypeId, span: Span) -> R<&'static str> {
    let e = enum_def(p, eid, span)?;
    let m = names::ident(&e.name.module, "module", span)?;
    let n = names::type_component(&e.name.name, e.origin, span)?;
    Ok(intern(format!("MakotoPkg.m_{m}.tag_{n}")))
}

/// `MakotoPkg.m_<module>.field_<E>_<k>_<i>` (A1 §11.2).
pub(crate) fn field_helper(p: &Program, eid: TypeId, k: u32, i: u32, span: Span) -> R<&'static str> {
    let e = enum_def(p, eid, span)?;
    let m = names::ident(&e.name.module, "module", span)?;
    let n = names::type_component(&e.name.name, e.origin, span)?;
    Ok(intern(format!("MakotoPkg.m_{m}.field_{n}_{k}_{i}")))
}

/// [0.2] The tag of an enum or `Option` value (A1 §11.2): `tag_<E> e` for an enum, and
/// `if Option.isSome e = true then 1 else 0` for an `Option` (`None` is variant 0).
pub(crate) fn tag_of(p: &Program, ty: &Ty, e: Term, span: Span) -> R<Term> {
    match ty.base(p) {
        Ty::Enum(id) => Ok(app1(tag_helper(p, *id, span)?, e)),
        Ty::Option(_) => Ok(Term::Ite(Box::new(eq(app1("Option.isSome", e), Term::BTrue)), Box::new(int(1)), Box::new(int(0)))),
        _ => Err(shape(span, "the tag of a value that is neither an enum nor an Option")),
    }
}

/// [0.2] The claim that an enum or `Option` value holds variant `k`.
pub(crate) fn has_variant(p: &Program, ty: &Ty, e: Term, k: u32, span: Span) -> R<Term> {
    match ty.base(p) {
        Ty::Enum(id) => {
            let ed = enum_def(p, *id, span)?;
            if (k as usize) >= ed.variants.len() {
                return Err(shape(span, format!("enum variant #{k} does not exist")));
            }
            if ed.has_payloads() {
                Ok(eq(app1(tag_helper(p, *id, span)?, e), int(k)))
            } else {
                Ok(eq(e, variant_term(p, *id, k, span)?))
            }
        }
        Ty::Option(_) => match k {
            0 => Ok(eq(app1("Option.isSome", e), Term::BFalse)),
            1 => Ok(eq(app1("Option.isSome", e), Term::BTrue)),
            _ => Err(shape(span, "`Option` has two variants")),
        },
        _ => Err(shape(span, "a variant test on a value that is neither an enum nor an Option")),
    }
}

/// [0.2] Payload field `i` of variant `k` (A1 §11.2): the projector `e.field_<k>_<i>` of an
/// enum, and `Option.getD e d` (with the carrier default `d`) for the payload of `Some`. Both
/// are total; they denote the payload where the value holds variant `k`.
pub(crate) fn payload_of(p: &Program, ty: &Ty, e: Term, k: u32, i: u32, span: Span) -> R<(Term, Ty)> {
    match ty.base(p) {
        Ty::Enum(id) => {
            let ed = enum_def(p, *id, span)?;
            let fty = ed.payload(k).get(i as usize).cloned().ok_or_else(|| shape(span, format!("payload field #{i} of variant #{k} does not exist")))?;
            Ok((app1(field_helper(p, *id, k, i, span)?, e), fty))
        }
        Ty::Option(t) if k == 1 && i == 0 => {
            let d = default_term(p, t, span)?;
            Ok((app(Term::Const("Option.getD"), vec![e, d]), (**t).clone()))
        }
        _ => Err(shape(span, "a payload projection from a value that is neither an enum nor an Option")),
    }
}

/// The carrier default (A1 §3), as an explicit term.
pub(crate) fn default_term(p: &Program, t: &Ty, span: Span) -> R<Term> {
    Ok(match t {
        Ty::Unit => Term::Unit,
        Ty::Bool => Term::BFalse,
        Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => int(0),
        Ty::Refined(id) => default_term(p, &refine_def(p, *id, span)?.base, span)?,
        Ty::Enum(id) => guarded(Expanding::Default, *id, span, || {
            let mut args = Vec::new();
            for t in enum_def(p, *id, span)?.payload(0) {
                args.push(default_term(p, t, span)?);
            }
            variant_value(p, *id, 0, args, span)
        })?,
        Ty::Struct(id) => guarded(Expanding::Default, *id, span, || {
            let s = struct_def(p, *id, span)?;
            let mut fields = Vec::new();
            for (i, f) in s.fields.iter().enumerate() {
                fields.push((format!("f_{}", names::field_component(s, i, span)?), default_term(p, &f.ty, span)?));
            }
            Ok(Term::StructLit(named(p, *id, span)?, fields))
        })?,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) => Term::ListLit(carrier(p, e, span)?, Vec::new()),
        Ty::Option(e) => Term::NoneLit(carrier(p, e, span)?),
        Ty::Box(e) | Ty::Shared(e) => default_term(p, e, span)?,
        Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => Term::Unit,
        Ty::Vec(el) => Term::StructLit(carrier(p, t, span)?, vec![
            ("elems".into(), Term::ListLit(carrier(p, el, span)?, Vec::new())),
            ("cap".into(), int(0)),
        ]),
        Ty::MathMap(..) | Ty::MathSet(_) => empty_collection(p, t, span)?,
    })
}

/// [0.2] The named refinements a type carries directly, base to outermost (`A = B where φ`
/// with `B = T where ψ` gives `[B, A]`); empty for a type that is not refined.
pub(crate) fn refinement_chain(p: &Program, t: &Ty, span: Span) -> R<Vec<TypeId>> {
    let mut out = Vec::new();
    let mut cur = t.clone();
    while let Ty::Refined(id) = cur {
        out.push(id);
        cur = refine_def(p, id, span)?.base.clone();
    }
    out.reverse();
    Ok(out)
}

/// A refinement predicate that a type has: a named refinement or `nat`'s `0 ≤ value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pred {
    Named(TypeId),
    Nat,
}

/// The predicates of a scalar type, base to outermost.
pub(crate) fn pred_chain(p: &Program, t: &Ty, span: Span) -> R<Vec<Pred>> {
    Ok(match t {
        Ty::Refined(id) => {
            let mut v = pred_chain(p, &refine_def(p, *id, span)?.base, span)?;
            v.push(Pred::Named(*id));
            v
        }
        Ty::MathNat => vec![Pred::Nat],
        _ => Vec::new(),
    })
}

/// The predicates `dst` has and `src` lacks, base to outermost (ch. 02 §7, ch. 04 §2.2).
pub(crate) fn missing_preds(p: &Program, src: &Ty, dst: &Ty, span: Span) -> R<Vec<Pred>> {
    let have = pred_chain(p, src, span)?;
    Ok(pred_chain(p, dst, span)?.into_iter().filter(|q| !have.contains(q)).collect())
}

/// The claim of one predicate at a value.
pub(crate) fn pred_claim(p: &Program, q: Pred, v: &Term, span: Span) -> R<Term> {
    match q {
        Pred::Nat => Ok(le(int(0), v.clone())),
        Pred::Named(id) => {
            let r = refine_def(p, id, span)?;
            let env = Env::for_self(v.clone());
            Rn::new(p, &env, false).prop(&r.pred)
        }
    }
}

/// `wf_T(e)` at nesting depth `depth` (A1 §5), with erasure of syntactic `True`.
pub(crate) fn wf(p: &Program, t: &Ty, e: &Term, depth: u32, span: Span) -> R<Term> {
    let w = || Bv::new(format!("w{depth}"));
    Ok(match t {
        Ty::Unit | Ty::Bool | Ty::BigInt | Ty::MathInt => Term::True,
        Ty::Enum(id) => {
            // [0.2] A1 §11.3: for the active variant, the `wf` of each payload field. Written
            // with the tag and projector helpers, `∧ₖ (tag_E e = k → ∧ᵢ wf(field_E_k_i e))`,
            // which is equivalent to A1's `match` (the projectors agree with the constructor
            // arguments on their variant); `True` when every arm is `True`, always so for a
            // fieldless enum.
            guarded(Expanding::Wf, *id, span, || {
                let ed = enum_def(p, *id, span)?;
                let mut arms = Vec::new();
                for k in 0..ed.variants.len() as u32 {
                    let mut parts = Vec::new();
                    for (i, fty) in ed.payload(k).iter().enumerate() {
                        let (v, _) = payload_of(p, t, e.clone(), k, i as u32, span)?;
                        parts.push(wf(p, fty, &v, depth, span)?);
                    }
                    let body = conj(parts);
                    if !body.is_true() {
                        arms.push(imp(has_variant(p, t, e.clone(), k, span)?, body));
                    }
                }
                Ok(conj(arms))
            })?
        }
        Ty::Int(it) => conj(vec![le(int(it.min_big()), e.clone()), le(e.clone(), int(it.max_big()))]),
        Ty::MathNat | Ty::BigUint => le(int(0), e.clone()),
        Ty::Refined(id) => {
            let r = refine_def(p, *id, span)?;
            conj(vec![wf(p, &r.base, e, depth, span)?, pred_claim(p, Pred::Named(*id), e, span)?])
        }
        Ty::Array(el, n) => {
            let b = w();
            let body = wf(p, el, &seq_get(e.clone(), b.var()), depth + 1, span)?;
            let q = quant_guarded(b.clone(), Carrier::Int, vec![le(int(0), b.var()), lt(b.var(), int(*n))], body);
            conj(vec![eq(seq_len(e.clone()), int(*n)), q])
        }
        Ty::Slice(el) => {
            let b = w();
            let body = wf(p, el, &seq_get(e.clone(), b.var()), depth + 1, span)?;
            let q = quant_guarded(b.clone(), Carrier::Int, vec![le(int(0), b.var()), lt(b.var(), seq_len(e.clone()))], body);
            let limit: BigInt = if wide_slices(p) {
                // [0.2] ch. 04 §9.2: a slice may be lent from a `Vec`.
                BigInt::from(u64::MAX)
            } else if **el == Ty::Int(IntTy::U8) {
                MAX_SCRATCH_BYTES.into()
            } else {
                65535.into()
            };
            conj(vec![le(int(0), seq_len(e.clone())), le(seq_len(e.clone()), int(limit)), q])
        }
        Ty::Seq(el) => {
            let b = w();
            let body = wf(p, el, &seq_get(e.clone(), b.var()), depth + 1, span)?;
            quant_guarded(b.clone(), Carrier::Int, vec![le(int(0), b.var()), lt(b.var(), seq_len(e.clone()))], body)
        }
        Ty::Option(el) => {
            let b = w();
            let body = wf(p, el, &b.var(), depth + 1, span)?;
            quant_guarded(b.clone(), carrier(p, el, span)?, vec![eq(e.clone(), app1("some", b.var()))], body)
        }
        Ty::Struct(id) => guarded(Expanding::Wf, *id, span, || {
            let s = struct_def(p, *id, span)?;
            if let Some(tail) = recursive::tail(p, *id, s)? {
                return recursive::struct_wf(p, s, tail, e, depth, span);
            }
            let mut parts = Vec::new();
            for (i, f) in s.fields.iter().enumerate() {
                let fname = format!("f_{}", names::field_component(s, i, span)?);
                parts.push(wf(p, &f.ty, &Term::Proj(Box::new(e.clone()), fname), depth, span)?);
            }
            Ok(conj(parts))
        })?,
        Ty::Box(el) | Ty::Shared(el) => wf(p, el, e, depth, span)?,
        Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => Term::True,
        Ty::Vec(el) => {
            let elems = elements(p, t, e.clone());
            let cap = app1("Makoto.V2.cap", e.clone());
            let b = w();
            let body = wf(p, el, &seq_get(elems.clone(), b.var()), depth + 1, span)?;
            let len = seq_len(elems);
            let q = quant_guarded(b.clone(), Carrier::Int, vec![le(int(0), b.var()), lt(b.var(), len.clone())], body);
            conj(vec![le(len, cap.clone()), le(cap, int(u64::MAX)), q])
        }
        Ty::MathMap(kt, vt) => {
            let k = w();
            let v = Bv::new(format!("v{depth}"));
            let lookup = app(Term::Const("Makoto.V2.Map.get"), vec![e.clone(), k.var()]);
            let present = eq(lookup, app1("some", v.var()));
            let entry = conj(vec![wf(p, kt, &k.var(), depth + 1, span)?, wf(p, vt, &v.var(), depth + 1, span)?]);
            let values = quant_guarded(v, carrier(p, vt, span)?, vec![present], entry);
            let entries = quant_guarded(k, carrier(p, kt, span)?, vec![], values);
            conj(vec![app1("Makoto.V2.Set.finite", app1("Makoto.V2.Map.dom", e.clone())), entries])
        }
        Ty::MathSet(el) => {
            let x = w();
            let member = eq(app(Term::Const("Makoto.V2.Set.contains"), vec![e.clone(), x.var()]), Term::BTrue);
            let body = wf(p, el, &x.var(), depth + 1, span)?;
            let entries = quant_guarded(x, carrier(p, el, span)?, vec![member], body);
            conj(vec![app1("Makoto.V2.Set.finite", e.clone()), entries])
        }
    })
}

/// What [`guarded`] is expanding.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Expanding {
    Wf,
    Default,
}

thread_local! {
    static EXPANDING: std::cell::RefCell<Vec<(Expanding, TypeId)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// [0.2] Refuse to expand a named type twice on the same path. For a supported recursive
/// record the option default ends at `none` and the recursive `wf` call is emitted by name.
/// Every other field is still subject to this guard.
fn guarded<T>(kind: Expanding, id: TypeId, span: Span, f: impl FnOnce() -> R<T>) -> R<T> {
    let again = EXPANDING.with(|x| x.borrow().contains(&(kind, id)));
    if again {
        return Err(shape(span, "a recursive type: its well-formedness and default are not finite terms (A1 §11.1, §11.3)"));
    }
    EXPANDING.with(|x| x.borrow_mut().push((kind, id)));
    let r = f();
    EXPANDING.with(|x| {
        x.borrow_mut().pop();
    });
    r
}

thread_local! {
    /// The slice-bound decision of the programs whose goals are being generated on this
    /// thread, innermost last, keyed by the program's address (see [`SliceBounds`]).
    static SLICE_BOUNDS: std::cell::RefCell<Vec<(usize, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// [0.2] Caches, for the dynamic extent of one goal generation, whether the program uses a
/// 0.2 construct and so gets the slice bound of ch. 04 §9.2 (see `crate::profile`). The key
/// is the program's address, which cannot change while the program is borrowed; a lookup
/// for any other program recomputes the answer, so the cache never decides wrongly.
pub(crate) struct SliceBounds;

impl SliceBounds {
    pub(crate) fn enter(p: &Program, _rules: crate::model::Rules) -> SliceBounds {
        let wide = crate::profile::uses_02(p);
        SLICE_BOUNDS.with(|s| s.borrow_mut().push((p as *const Program as usize, wide)));
        SliceBounds
    }
}

impl Drop for SliceBounds {
    fn drop(&mut self) {
        SLICE_BOUNDS.with(|s| {
            s.borrow_mut().pop();
        });
    }
}

/// Whether slices of this program have the 0.2 length bound `2^64 − 1`.
pub(crate) fn wide_slices(p: &Program) -> bool {
    let key = p as *const Program as usize;
    let cached = SLICE_BOUNDS.with(|s| s.borrow().iter().rev().find(|(k, _)| *k == key).map(|(_, w)| *w));
    cached.unwrap_or_else(|| crate::profile::uses_02(p))
}

/// `∀ b : C, g₁ → … → body`, erased to `True` when the body is `True`.
pub(crate) fn quant_guarded(b: Bv, c: Carrier, guards: Vec<Term>, body: Term) -> Term {
    if body.is_true() {
        return Term::True;
    }
    Term::Forall(b, c, Box::new(imp_chain(guards, body)))
}

/// Whether the type is an aggregate containing a refinement (or `nat`) — ch. 04 §2.5 step 2.
pub(crate) fn aggregate_with_refinement(p: &Program, t: &Ty, span: Span) -> R<bool> {
    fn contains(p: &Program, t: &Ty, span: Span, seen: &mut Vec<TypeId>) -> R<bool> {
        Ok(match t {
            Ty::Refined(_) | Ty::MathNat => true,
            Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) | Ty::Option(e) => contains(p, e, span, seen)?,
            Ty::Box(e) | Ty::Shared(e) | Ty::Vec(e) | Ty::MathSet(e) => contains(p, e, span, seen)?,
            Ty::MathMap(k, v) => contains(p, k, span, seen)? || contains(p, v, span, seen)?,
            Ty::Enum(id) => {
                if seen.contains(id) {
                    return Ok(false);
                }
                seen.push(*id);
                let ed = enum_def(p, *id, span)?;
                let mut any = false;
                for k in 0..ed.variants.len() as u32 {
                    for t in ed.payload(k) {
                        any |= contains(p, t, span, seen)?;
                    }
                }
                any
            }
            Ty::Struct(id) => {
                if seen.contains(id) {
                    return Ok(false);
                }
                seen.push(*id);
                let s = struct_def(p, *id, span)?;
                let mut any = false;
                for f in &s.fields {
                    any |= contains(p, &f.ty, span, seen)?;
                }
                any
            }
            _ => false,
        })
    }
    Ok(match t {
        Ty::Array(..) | Ty::Slice(_) | Ty::Seq(_) | Ty::Option(_) | Ty::Struct(_) => contains(p, t, span, &mut Vec::new())?,
        Ty::Box(_) | Ty::Shared(_) | Ty::Vec(_) | Ty::MathMap(..) | Ty::MathSet(_) => contains(p, t, span, &mut Vec::new())?,
        Ty::Enum(id) if enum_def(p, *id, span)?.has_payloads() => contains(p, t, span, &mut Vec::new())?,
        _ => false,
    })
}

// -------------------------------------------------------------------------------------------
// Machine-word operations (A1 §6.1), shared by executable statements and `Machine` nodes.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WordOp {
    Cast,
    CastWrap,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    Shl,
    ShlWrap,
    Shr,
    AddWrap,
    SubWrap,
    MulWrap,
}

impl From<MachineOp> for WordOp {
    fn from(m: MachineOp) -> WordOp {
        match m {
            MachineOp::Cast => WordOp::Cast,
            MachineOp::CastWrap => WordOp::CastWrap,
            MachineOp::BitAnd => WordOp::BitAnd,
            MachineOp::BitOr => WordOp::BitOr,
            MachineOp::BitXor => WordOp::BitXor,
            MachineOp::BitNot => WordOp::BitNot,
            MachineOp::Shl => WordOp::Shl,
            MachineOp::ShlWrap => WordOp::ShlWrap,
            MachineOp::Shr => WordOp::Shr,
            MachineOp::AddWrap => WordOp::AddWrap,
            MachineOp::SubWrap => WordOp::SubWrap,
            MachineOp::MulWrap => WordOp::MulWrap,
        }
    }
}

fn pow2(k: u32) -> BigInt {
    BigInt::from(1) << k
}

/// The modular wrap of an exact value into `t` (A1 §6.1).
pub(crate) fn wrap(x: Term, t: IntTy) -> Term {
    let m = int(pow2(t.bits()));
    if t.signed() {
        let h = int(pow2(t.bits() - 1));
        infix(Op::Sub, infix(Op::Mod, infix(Op::Add, x, h.clone()), m), h)
    } else {
        infix(Op::Mod, x, m)
    }
}

/// A constant shift count in `[0, N)`, if the count is a literal.
pub(crate) fn const_count(k: Option<&BigInt>, t: IntTy) -> Option<u32> {
    let k = k?;
    let n = BigInt::from(t.bits());
    if *k >= BigInt::from(0) && *k < n {
        u32::try_from(k.clone()).ok()
    } else {
        None
    }
}

/// The exact value of `a << k` (before any wrap).
pub(crate) fn shl_value(a: Term, k: Term, kc: Option<u32>) -> Term {
    match kc {
        Some(c) => infix(Op::Mul, a, int(pow2(c))),
        None => infix(Op::Mul, a, app1("Makoto.pow2", k)),
    }
}

/// The value of a machine-word operation. `args` are the rendered operands; `kc` is the
/// constant count of a shift, if any.
pub(crate) fn word_value(op: WordOp, t: IntTy, args: &[Term], kc: Option<u32>, span: Span) -> R<Term> {
    let a = args.first().cloned().ok_or_else(|| shape(span, "machine operation without operands"))?;
    let b = || args.get(1).cloned().ok_or_else(|| shape(span, "binary machine operation with one operand"));
    let bits = |f: &'static str, b: Term| {
        app(Term::Const(f), vec![nat(t.bits()), if t.signed() { Term::BTrue } else { Term::BFalse }, a.clone(), b])
    };
    Ok(match op {
        WordOp::Cast => a,
        WordOp::CastWrap => wrap(a, t),
        WordOp::BitAnd => bits("Makoto.band", b()?),
        WordOp::BitOr => bits("Makoto.bor", b()?),
        WordOp::BitXor => bits("Makoto.bxor", b()?),
        WordOp::BitNot => {
            if t.signed() {
                infix(Op::Sub, Term::Neg(Box::new(a)), int(1))
            } else {
                infix(Op::Sub, int(pow2(t.bits()) - 1), a)
            }
        }
        WordOp::Shl => shl_value(a, b()?, kc),
        WordOp::ShlWrap => wrap(shl_value(a, b()?, kc), t),
        WordOp::Shr => match kc {
            Some(c) => infix(Op::Div, a, int(pow2(c))),
            None => infix(Op::Div, a, app1("Makoto.pow2", b()?)),
        },
        WordOp::AddWrap => wrap(infix(Op::Add, a, b()?), t),
        WordOp::SubWrap => wrap(infix(Op::Sub, a, b()?), t),
        WordOp::MulWrap => wrap(infix(Op::Mul, a, b()?), t),
    })
}

/// A literal power of two is written out up to this exponent. A larger constant count keeps
/// the equal term `Makoto.pow2 k`, so a short source literal cannot produce a huge statement.
const MAX_LITERAL_SHIFT: u32 = 65_536;

/// `2^k` for a rendered u32 shift count.
fn big_power(k: Term) -> Term {
    match &k {
        Term::Int(n) => match u32::try_from(n) {
            Ok(c) if c <= MAX_LITERAL_SHIFT => int(pow2(c)),
            _ => app1("Makoto.pow2", k),
        },
        _ => app1("Makoto.pow2", k),
    }
}

/// `(a * a + b * b + 1).toNat`: a width at which the two's-complement patterns of `a` and
/// `b` represent both exactly, since `2 ^ (a * a + b * b) > max |a| |b|`. The signed result of
/// a fixed-width bitwise operation at such a width is the unbounded one.
pub(crate) fn big_width(a: &Term, b: &Term) -> Term {
    let square = |x: &Term| infix(Op::Mul, x.clone(), x.clone());
    Term::Proj(Box::new(infix(Op::Add, infix(Op::Add, square(a), square(b)), int(1))), "toNat".into())
}

/// The value of a bitwise operation or shift on arbitrary-precision integers (A1 §6.1).
/// A nonnegative literal mask `2^k - 1` selects the Euclidean remainder modulo `2^k`, also
/// for a negative operand.
pub(crate) fn big_bits_value(op: MachineOp, args: &[Term], span: Span) -> R<Term> {
    let a = args.first().cloned().ok_or_else(|| shape(span, "bitwise operation without operands"))?;
    let b = || args.get(1).cloned().ok_or_else(|| shape(span, "binary bitwise operation with one operand"));
    let bits = |f: &'static str, b: Term| app(Term::Const(f), vec![big_width(&a, &b), Term::BTrue, a.clone(), b]);
    let modulus = |t: &Term| match t {
        Term::Int(n) if n.sign() == num_bigint::Sign::Plus => Some(n + 1u8).filter(|m| m.magnitude().count_ones() == 1),
        _ => None,
    };
    Ok(match op {
        MachineOp::BitNot => infix(Op::Sub, Term::Neg(Box::new(a)), int(1)),
        MachineOp::BitAnd => {
            let b = b()?;
            match (modulus(&b), modulus(&a)) {
                (Some(m), _) => infix(Op::Mod, a, int(m)),
                (None, Some(m)) => infix(Op::Mod, b, int(m)),
                _ => bits("Makoto.band", b),
            }
        }
        MachineOp::BitOr => bits("Makoto.bor", b()?),
        MachineOp::BitXor => bits("Makoto.bxor", b()?),
        MachineOp::Shl => infix(Op::Mul, a, big_power(b()?)),
        MachineOp::Shr => infix(Op::Div, a, big_power(b()?)),
        _ => return Err(shape(span, "arbitrary-precision operation with a machine width")),
    })
}

/// Whether [`big_bits_value`] used a bitwise function or a symbolic power. Its other results
/// are already linear in the operands and a literal.
pub(crate) fn has_opaque_bits(value: &Term) -> bool {
    match value {
        Term::App(f, _) => matches!(f.as_ref(), Term::Const(_)),
        Term::Infix(_, _, power) => matches!(power.as_ref(), Term::App(..)),
        _ => false,
    }
}

/// Bounds of `d = a op b` that hold for every pair of integers (A1 §6.1). They supplement the
/// defining equation, whose bitwise function or symbolic power has no linear content.
pub(crate) fn big_bits_facts(op: MachineOp, a: &Term, b: &Term, d: &Term) -> Vec<Term> {
    let le = |x: &Term, y: &Term| le(x.clone(), y.clone());
    let zero = int(0);
    let nonneg = |x: &Term| le(&zero, x);
    let sum = infix(Op::Add, a.clone(), b.clone());
    match op {
        MachineOp::BitAnd => [a, b].into_iter().map(|x| imp(nonneg(x), and(nonneg(d), le(d, x)))).collect(),
        MachineOp::BitOr => vec![imp(and(nonneg(a), nonneg(b)), and(and(le(a, d), le(b, d)), le(d, &sum)))],
        MachineOp::BitXor => vec![imp(and(nonneg(a), nonneg(b)), and(nonneg(d), le(d, &sum)))],
        MachineOp::Shl => vec![imp(nonneg(a), le(a, d)), imp(le(a, &zero), le(d, a))],
        MachineOp::Shr => vec![imp(nonneg(a), and(nonneg(d), le(d, a))), imp(lt(a.clone(), zero.clone()), and(le(a, d), lt(d.clone(), zero.clone())))],
        _ => vec![],
    }
}

/// `(min_T : Int) ≤ v ∧ v ≤ (max_T : Int)`
pub(crate) fn range_claim(v: Term, t: IntTy) -> Term {
    and(le(int(t.min_big()), v.clone()), le(v, int(t.max_big())))
}

// -------------------------------------------------------------------------------------------
// Specification expressions

/// What locals, `old`, `result` and `self` denote while rendering.
#[derive(Clone, Debug, Default)]
pub(crate) struct Env {
    pub cur: Vec<Option<Term>>,
    pub old: Vec<Option<Term>>,
    pub result: Option<Term>,
    pub self_val: Option<Term>,
    pub bound: BTreeMap<u32, Term>,
}

impl Env {
    pub fn for_self(v: Term) -> Env {
        Env { self_val: Some(v), ..Env::default() }
    }
}

/// The renderer of one specification expression.
pub(crate) struct Rn<'a> {
    pub p: &'a Program,
    env: &'a Env,
    in_old: bool,
    /// Bound variables introduced while rendering (and `let` substitutions).
    bound: BTreeMap<u32, Term>,
    /// Inside a recursive spec function definition (A1 §7).
    rec: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Prop,
    Data,
}

impl<'a> Rn<'a> {
    pub fn new(p: &'a Program, env: &'a Env, in_old: bool) -> Rn<'a> {
        Rn { p, env, in_old, bound: BTreeMap::new(), rec: false }
    }

    /// A renderer for the body of a recursive spec function.
    pub fn recursive(p: &'a Program, env: &'a Env) -> Rn<'a> {
        Rn { p, env, in_old: false, bound: BTreeMap::new(), rec: true }
    }

    pub fn prop(&mut self, e: &Spec) -> R<Term> {
        self.render(e, Mode::Prop)
    }

    pub fn data(&mut self, e: &Spec) -> R<Term> {
        self.render(e, Mode::Data)
    }

    fn local(&self, l: LocalId, span: Span) -> R<Term> {
        let table = if self.in_old { &self.env.old } else { &self.env.cur };
        table
            .get(l.index())
            .and_then(|t| t.clone())
            .ok_or_else(|| shape(span, format!("local #{} has no value here{}", l.0, if self.in_old { " (in `old`)" } else { "" })))
    }

    fn bound_var(&self, b: BoundId, span: Span) -> R<Term> {
        self.bound
            .get(&b.0)
            .or_else(|| self.env.bound.get(&b.0))
            .cloned()
            .ok_or_else(|| shape(span, format!("bound variable #{} is not in scope", b.0)))
    }

    fn carrier(&self, t: &Ty, span: Span) -> R<Carrier> {
        carrier(self.p, t, span)
    }

    /// A conditional with condition `c` and branches `a`, `b` (A1 §6.2, §7).
    fn cond(&self, c: Term, a: Term, b: Term, mode: Mode, k: &Ty, span: Span) -> R<Term> {
        let kc = if mode == Mode::Prop { Carrier::Prop } else { self.carrier(k, span)? };
        Ok(if self.rec {
            let w = Bv::witness();
            if c.structurally_decidable() {
                Term::Dite(w, Box::new(c), Box::new(a), Box::new(b))
            } else {
                Term::CDite(kc, w, Box::new(c), Box::new(a), Box::new(b))
            }
        } else if mode == Mode::Prop {
            and(imp(c.clone(), a), imp(not(c), b))
        } else if c.structurally_decidable() {
            Term::Ite(Box::new(c), Box::new(a), Box::new(b))
        } else {
            Term::CIte(kc, Box::new(c), Box::new(a), Box::new(b))
        })
    }

    /// A propositional conditional inside a recursive definition (short-circuit operators).
    fn prop_cond(&self, c: Term, a: Term, b: Term) -> Term {
        let w = Bv::witness();
        if c.structurally_decidable() {
            Term::Dite(w, Box::new(c), Box::new(a), Box::new(b))
        } else {
            Term::CDite(Carrier::Prop, w, Box::new(c), Box::new(a), Box::new(b))
        }
    }

    fn render(&mut self, e: &Spec, mode: Mode) -> R<Term> {
        let p = self.p;
        let span = e.span;
        let boolean = is_bool(p, &e.ty);
        if mode == Mode::Prop && !boolean {
            return Err(shape(span, "a non-Boolean expression in proposition position"));
        }
        // A formula requested as data: its classical decision.
        let as_data = |t: Term| -> Term { app1("Makoto.toBool", t) };
        let stored = |t: Term, mode: Mode| -> Term {
            if mode == Mode::Prop {
                eq(t, Term::BTrue)
            } else {
                t
            }
        };
        Ok(match &e.kind {
            SpecKind::Local(l) => stored(self.local(*l, span)?, mode),
            SpecKind::Bound(b) => stored(self.bound_var(*b, span)?, mode),
            SpecKind::SelfValue => {
                let v = self.env.self_val.clone().ok_or_else(|| shape(span, "`self` outside a refinement predicate"))?;
                stored(v, mode)
            }
            SpecKind::Result => {
                let v = self.env.result.clone().ok_or_else(|| shape(span, "`result` has no value here"))?;
                stored(v, mode)
            }
            SpecKind::Old(a) => {
                let saved = self.in_old;
                self.in_old = true;
                let r = self.render(a, mode);
                self.in_old = saved;
                r?
            }
            SpecKind::Int(s) => {
                let v = parse_int(s).ok_or_else(|| shape(span, format!("integer literal `{s}`")))?;
                Term::Int(v)
            }
            SpecKind::Bool(b) => match (mode, b) {
                (Mode::Prop, true) => Term::True,
                (Mode::Prop, false) => Term::False,
                (Mode::Data, true) => Term::BTrue,
                (Mode::Data, false) => Term::BFalse,
            },
            SpecKind::Unit => Term::Unit,
            SpecKind::IntMin(t) => int(t.min_big()),
            SpecKind::IntMax(t) => int(t.max_big()),
            SpecKind::Lift(a) | SpecKind::Coerce(a) => self.render(a, mode)?,
            SpecKind::View(a) => self.seq(a)?,
            SpecKind::Not(a) => {
                let t = not(self.prop(a)?);
                if mode == Mode::Prop { t } else { as_data(t) }
            }
            SpecKind::Neg(a) => Term::Neg(Box::new(self.data(a)?)),
            SpecKind::Binary(op, a, b) => {
                use SpecBinOp as B;
                match op {
                    B::Add | B::Sub | B::Mul | B::Div | B::Mod => {
                        let o = match op {
                            B::Add => Op::Add,
                            B::Sub => Op::Sub,
                            B::Mul => Op::Mul,
                            B::Div => Op::Div,
                            _ => Op::Mod,
                        };
                        infix(o, self.data(a)?, self.data(b)?)
                    }
                    B::And | B::Or | B::Implies | B::Iff => {
                        let (pa, pb) = (self.prop(a)?, self.prop(b)?);
                        let t = if self.rec && *op != B::Iff {
                            match op {
                                B::And => self.prop_cond(pa, pb, Term::False),
                                B::Or => self.prop_cond(pa, Term::True, pb),
                                _ => self.prop_cond(pa, pb, Term::True),
                            }
                        } else {
                            let o = match op {
                                B::And => Op::And,
                                B::Or => Op::Or,
                                B::Implies => Op::Imp,
                                _ => Op::Iff,
                            };
                            infix(o, pa, pb)
                        };
                        if mode == Mode::Prop { t } else { as_data(t) }
                    }
                    B::Eq | B::Ne => {
                        let t = if is_bool(p, &a.ty) {
                            let iff = infix(Op::Iff, self.prop(a)?, self.prop(b)?);
                            if *op == B::Eq { iff } else { not(iff) }
                        } else {
                            infix(if *op == B::Eq { Op::Eq } else { Op::Ne }, self.data(a)?, self.data(b)?)
                        };
                        if mode == Mode::Prop { t } else { as_data(t) }
                    }
                    B::Lt | B::Le | B::Gt | B::Ge => {
                        let o = match op {
                            B::Lt => Op::Lt,
                            B::Le => Op::Le,
                            B::Gt => Op::Gt,
                            _ => Op::Ge,
                        };
                        let t = infix(o, self.data(a)?, self.data(b)?);
                        if mode == Mode::Prop { t } else { as_data(t) }
                    }
                }
            }
            SpecKind::BigBits(op, args) => {
                let xs = args.iter().map(|x| self.data(x)).collect::<R<Vec<_>>>()?;
                big_bits_value(*op, &xs, span)?
            }
            SpecKind::Machine(op, t, args) => {
                let mut xs = Vec::new();
                for x in args {
                    xs.push(self.data(x)?);
                }
                let kc = match (op, args.get(1).map(|s| &s.kind)) {
                    (MachineOp::Shl | MachineOp::ShlWrap | MachineOp::Shr, Some(SpecKind::Int(s))) => {
                        const_count(parse_int(s).as_ref(), *t)
                    }
                    _ => None,
                };
                word_value((*op).into(), *t, &xs, kc, span)?
            }
            SpecKind::Field(a, i) => {
                let sid = match peel(p, &a.ty) {
                    Ty::Struct(id) => *id,
                    _ => return Err(shape(span, "field projection from a non-struct")),
                };
                let (f, _) = field_name(p, sid, *i, span)?;
                stored(Term::Proj(Box::new(self.data(a)?), f), mode)
            }
            SpecKind::SeqLen(s) => seq_len(self.seq(s)?),
            SpecKind::SeqIndex(s, i) => stored(seq_get(self.seq(s)?, self.data(i)?), mode),
            SpecKind::SeqUpdate(s, i, v) => {
                app(Term::Const("Makoto.Seq.update"), vec![self.data(s)?, self.data(i)?, self.data(v)?])
            }
            SpecKind::SeqSubrange(s, a, b) => {
                app(Term::Const("Makoto.Seq.subrange"), vec![self.data(s)?, self.data(a)?, self.data(b)?])
            }
            SpecKind::SeqPush(s, v) => app(Term::Const("Makoto.Seq.push"), vec![self.data(s)?, self.data(v)?]),
            SpecKind::SeqConcat(s, t) => app(Term::Const("Makoto.Seq.concat"), vec![self.data(s)?, self.data(t)?]),
            SpecKind::SeqEmpty => Term::ListLit(self.elem_carrier(&e.ty, span)?, Vec::new()),
            // Closed vector examples have the capacity used by the interpreter
            // when translating a specification sequence to an executable value.
            SpecKind::SeqLit(xs) if matches!(e.ty, Ty::Vec(_)) => {
                let Ty::Vec(elem) = &e.ty else { unreachable!() };
                let values = xs.iter().map(|x| self.data(x)).collect::<R<Vec<_>>>()?;
                Term::StructLit(self.carrier(&e.ty, span)?, vec![
                    ("elems".into(), Term::ListLit(self.carrier(elem, span)?, values)),
                    ("cap".into(), int(xs.len())),
                ])
            }
            SpecKind::SeqLit(xs) | SpecKind::Array(xs) => {
                let c = self.elem_carrier(&e.ty, span)?;
                let mut ts = Vec::new();
                for x in xs {
                    ts.push(self.data(x)?);
                }
                Term::ListLit(c, ts)
            }
            SpecKind::Call(f, args) => {
                let sf = p.spec_fns.get(f.index()).ok_or_else(|| shape(span, "call of a missing spec function"))?;
                let mut ts = Vec::new();
                for a in args {
                    ts.push(self.data(a)?);
                }
                let call = app(spec_fn_term(sf, span)?, ts);
                if is_bool(p, &sf.ret) {
                    if mode == Mode::Prop { call } else { as_data(call) }
                } else {
                    call
                }
            }
            SpecKind::If(c, a, b) => {
                let ct = self.prop(c)?;
                let at = self.render(a, mode)?;
                let bt = self.render(b, mode)?;
                self.cond(ct, at, bt, mode, &e.ty, span)?
            }
            SpecKind::Match(s, arms) => self.render_match(s, arms, mode, &e.ty, span)?,
            SpecKind::Let(b, v, body) => {
                let vt = self.data(v)?;
                if self.rec {
                    let bv = Bv::new(names::bound(b.id.0, &b.name, span)?);
                    let c = self.carrier(&b.ty, span)?;
                    let saved = self.bound.insert(b.id.0, bv.var());
                    let r = self.render(body, mode);
                    restore(&mut self.bound, b.id.0, saved);
                    Term::Let(bv, c, Box::new(vt), Box::new(r?))
                } else {
                    let saved = self.bound.insert(b.id.0, vt);
                    let r = self.render(body, mode);
                    restore(&mut self.bound, b.id.0, saved);
                    r?
                }
            }
            SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
                let t = self.quantifier(bs, body, matches!(e.kind, SpecKind::Exists(..)), span)?;
                if mode == Mode::Prop { t } else { as_data(t) }
            }
            SpecKind::Struct(id, xs) => {
                let s = struct_def(p, *id, span)?;
                if s.fields.len() != xs.len() {
                    return Err(shape(span, "struct literal with the wrong number of fields"));
                }
                let mut fields = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    fields.push((format!("f_{}", names::field_component(s, i, span)?), self.data(x)?));
                }
                Term::StructLit(named(p, *id, span)?, fields)
            }
            SpecKind::Repeat(x, n) => app(Term::Const("List.replicate"), vec![nat(*n), self.data(x)?]),
            SpecKind::Some(x) => app1("some", self.data(x)?),
            SpecKind::None => match &e.ty {
                Ty::Option(pl) => Term::NoneLit(self.carrier(pl, span)?),
                _ => return Err(shape(span, "`None` of a non-Option type")),
            },
            SpecKind::Variant(id, i, payload) if payload.is_empty() => variant_term(p, *id, *i, span)?,
            SpecKind::Variant(id, i, payload) => {
                let mut args = Vec::new();
                for x in payload {
                    args.push(self.data(x)?);
                }
                variant_value(p, *id, *i, args, span)?
            }
            SpecKind::Tag(a) => tag_of(p, &a.ty, self.data(a)?, span)?,
            SpecKind::Capacity(a) => app1("Makoto.V2.cap", self.data(a)?),
            SpecKind::MapEmpty | SpecKind::SetEmpty => empty_collection(p, &e.ty, span)?,
            SpecKind::MapInsert(map, k, v) => app(Term::Const("Makoto.V2.Map.insert"), vec![self.data(map)?, self.data(k)?, self.data(v)?]),
            SpecKind::MapRemove(map, k) => app(Term::Const("Makoto.V2.Map.remove"), vec![self.data(map)?, self.data(k)?]),
            SpecKind::MapGet(map, k) => app(Term::Const("Makoto.V2.Map.get"), vec![self.data(map)?, self.data(k)?]),
            SpecKind::MapDom(map) => app1("Makoto.V2.Map.dom", self.data(map)?),
            SpecKind::SetInsert(s, x) => app(Term::Const("Makoto.V2.Set.insert"), vec![self.data(s)?, self.data(x)?]),
            SpecKind::SetRemove(s, x) => app(Term::Const("Makoto.V2.Set.remove"), vec![self.data(s)?, self.data(x)?]),
            SpecKind::SetContains(s, x) => stored(app(Term::Const("Makoto.V2.Set.contains"), vec![self.data(s)?, self.data(x)?]), mode),
            SpecKind::SetLen(s) => app1("Makoto.V2.Set.len", self.data(s)?),
        })
    }

    /// A sequence operand, including the implicit view of a vector.
    fn seq(&mut self, s: &Spec) -> R<Term> {
        Ok(elements(self.p, &s.ty, self.data(s)?))
    }

    fn elem_carrier(&self, t: &Ty, span: Span) -> R<Carrier> {
        match t {
            Ty::Seq(el) | Ty::Array(el, _) | Ty::Slice(el) => self.carrier(el, span),
            _ => Err(shape(span, "sequence literal of a non-sequence type")),
        }
    }

    /// `∀`/`∃` with typed or bounded binders, nested in order (A1 §6.2).
    fn quantifier(&mut self, bs: &[Binder], body: &Spec, exists: bool, span: Span) -> R<Term> {
        if self.rec {
            return self.quantifier_rec(bs, body, exists, span);
        }
        let mut saved = Vec::new();
        let mut opened: Vec<(Bv, Carrier, Option<Term>)> = Vec::new();
        let r = self.open_binders(bs, span, &mut saved, &mut opened).and_then(|_| self.prop(body));
        for (id, s) in saved.into_iter().rev() {
            restore(&mut self.bound, id, s);
        }
        Ok(close_quantifier(exists, opened, r?))
    }

    /// A quantifier inside a recursive definition (A1 §7, round-5 rule): the endpoints of a
    /// bounded binder are bound once, lower then upper, in typed `let`s `m<N>` in the
    /// preceding scope, and a nontrivial binder guard `G` becomes the dependent conditional
    /// `if cN : G then P else True` (`… else False` for `∃`), so a self-call in the body is
    /// under its guard.
    fn quantifier_rec(&mut self, bs: &[Binder], body: &Spec, exists: bool, span: Span) -> R<Term> {
        let Some((b, rest)) = bs.split_first() else { return self.prop(body) };
        let bv = Bv::new(names::bound(b.id.0, &b.name, span)?);
        let mut lets = Vec::new();
        let (c, guard) = match &b.range {
            Some(r) => {
                let lo = self.data(&r.0)?;
                let hi = self.data(&r.1)?;
                let (ml, mh) = (Bv::match_let(), Bv::match_let());
                let g = and(le(ml.var(), bv.var()), lt(bv.var(), mh.var()));
                lets.push((ml, lo));
                lets.push((mh, hi));
                (Carrier::Int, Some(g))
            }
            None => {
                let w = wf(self.p, &b.ty, &bv.var(), 0, span)?;
                (self.carrier(&b.ty, span)?, if w.is_true() { None } else { Some(w) })
            }
        };
        let saved = self.bound.insert(b.id.0, bv.var());
        let inner = self.quantifier_rec(rest, body, exists, span);
        restore(&mut self.bound, b.id.0, saved);
        let inner = inner?;
        let guarded = match guard {
            Some(g) => self.prop_cond(g, inner, if exists { Term::False } else { Term::True }),
            None => inner,
        };
        let mut t = if exists { Term::Exists(bv, c, Box::new(guarded)) } else { Term::Forall(bv, c, Box::new(guarded)) };
        for (m, v) in lets.into_iter().rev() {
            t = Term::Let(m, Carrier::Int, Box::new(v), Box::new(t));
        }
        Ok(t)
    }

    /// Open quantifier binders in order: a bounded binder's endpoints are rendered in the
    /// scope of the preceding binders; a typed binder is guarded by its nontrivial `wf`.
    pub(crate) fn open_binders(
        &mut self,
        bs: &[Binder],
        span: Span,
        saved: &mut Vec<(u32, Option<Term>)>,
        opened: &mut Vec<(Bv, Carrier, Option<Term>)>,
    ) -> R<()> {
        for b in bs {
            let bv = Bv::new(names::bound(b.id.0, &b.name, span)?);
            let (c, guard) = match &b.range {
                Some(r) => {
                    let lo = self.data(&r.0)?;
                    let hi = self.data(&r.1)?;
                    (Carrier::Int, Some(and(le(lo, bv.var()), lt(bv.var(), hi))))
                }
                None => {
                    let w = wf(self.p, &b.ty, &bv.var(), 0, span)?;
                    (self.carrier(&b.ty, span)?, if w.is_true() { None } else { Some(w) })
                }
            };
            saved.push((b.id.0, self.bound.insert(b.id.0, bv.var())));
            opened.push((bv, c, guard));
        }
        Ok(())
    }

    fn render_match(&mut self, s: &Spec, arms: &[SpecArm], mode: Mode, ty: &Ty, span: Span) -> R<Term> {
        let value = self.data(s)?;
        if self.rec {
            // Inside a recursive definition the scrutinee is bound once, before any arm is
            // selected, so a self-call in it stays in the emitted term (round-5 rule).
            let m = Bv::match_let();
            let c = self.carrier(&s.ty, span)?;
            let body = self.match_on(m.var(), s, arms, mode, ty, span)?;
            return Ok(Term::Let(m, c, Box::new(value), Box::new(body)));
        }
        self.match_on(value, s, arms, mode, ty, span)
    }

    fn match_on(&mut self, st: Term, s: &Spec, arms: &[SpecArm], mode: Mode, ty: &Ty, span: Span) -> R<Term> {
        let p = self.p;
        if let Ty::Enum(eid) = s.ty.base(p) {
            if enum_def(p, *eid, span)?.has_payloads() {
                return self.payload_tree(&st, &s.ty, arms, 0, mode, ty, span);
            }
        }
        match s.ty.base(p) {
            Ty::Option(_) | Ty::Enum(_) => {
                let mut out = Vec::new();
                for arm in arms {
                    let (pat, saved) = match &arm.pattern {
                        SpecPattern::Some(Some(b)) => {
                            let bv = Bv::new(names::bound(b.id.0, &b.name, span)?);
                            let saved = self.bound.insert(b.id.0, bv.var());
                            (Pat::Some(Some(bv)), Some((b.id.0, saved)))
                        }
                        SpecPattern::Some(None) => (Pat::Some(None), None),
                        SpecPattern::None => (Pat::None, None),
                        SpecPattern::Variant(i) => match s.ty.base(p) {
                            Ty::Enum(eid) => (variant_pat(p, *eid, *i, span)?, None),
                            _ => return Err(shape(span, "variant pattern on a non-enum")),
                        },
                        SpecPattern::Wildcard => (Pat::Wild, None),
                        SpecPattern::Int(_) | SpecPattern::Bool(_) => {
                            return Err(shape(span, "literal pattern on an Option or enum"))
                        }
                        // `Option`: `Bind` is the general spelling of `Some(b)` and `None`.
                        SpecPattern::Bind { variant: 1, binders } if matches!(s.ty.base(p), Ty::Option(_)) && binders.len() == 1 => {
                            match &binders[0] {
                                Some(b) => {
                                    let bv = Bv::new(names::bound(b.id.0, &b.name, span)?);
                                    let saved = self.bound.insert(b.id.0, bv.var());
                                    (Pat::Some(Some(bv)), Some((b.id.0, saved)))
                                }
                                None => (Pat::Some(None), None),
                            }
                        }
                        SpecPattern::Bind { variant: 0, binders } if matches!(s.ty.base(p), Ty::Option(_)) && binders.is_empty() => (Pat::None, None),
                        SpecPattern::Bind { .. } => return Err(shape(span, "a binding pattern that does not fit its scrutinee")),
                    };
                    let body = self.render(&arm.body, mode);
                    if let Some((id, sv)) = saved {
                        restore(&mut self.bound, id, sv);
                    }
                    out.push((pat, body?));
                }
                Ok(Term::Match(Box::new(st), out))
            }
            Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::Bool => self.match_tree(&st, &s.ty, arms, 0, mode, ty, span),
            _ => Err(shape(span, "match on a type that cannot be matched")),
        }
    }

    /// [0.2] A match on an enum with payloads: the conditional tree over its tag, each binder
    /// standing for its payload projector (A1 §11.2). Projectors are total, so the tree has the
    /// value of the match; the final branch after the last arm is unreachable for an
    /// exhaustive match and has the raw-carrier default (or `False`).
    #[allow(clippy::too_many_arguments)]
    fn payload_tree(&mut self, st: &Term, sty: &Ty, arms: &[SpecArm], k: usize, mode: Mode, ty: &Ty, span: Span) -> R<Term> {
        let p = self.p;
        let Some(arm) = arms.get(k) else {
            return if mode == Mode::Prop { Ok(Term::False) } else { default_term(p, ty, span) };
        };
        let (test, binds) = match &arm.pattern {
            SpecPattern::Wildcard => return self.render(&arm.body, mode),
            SpecPattern::Variant(v) => (has_variant(p, sty, st.clone(), *v, span)?, Vec::new()),
            SpecPattern::Bind { variant, binders } => {
                let mut binds = Vec::new();
                for (i, b) in binders.iter().enumerate() {
                    if let Some(b) = b {
                        let (v, _) = payload_of(p, sty, st.clone(), *variant, i as u32, span)?;
                        binds.push((b.id.0, v));
                    }
                }
                (has_variant(p, sty, st.clone(), *variant, span)?, binds)
            }
            _ => return Err(shape(span, "a pattern that does not fit an enum with payloads")),
        };
        let mut saved = Vec::new();
        for (id, v) in binds {
            saved.push((id, self.bound.insert(id, v)));
        }
        let then = self.render(&arm.body, mode);
        for (id, sv) in saved.into_iter().rev() {
            restore(&mut self.bound, id, sv);
        }
        let then = then?;
        let rest = self.payload_tree(st, sty, arms, k + 1, mode, ty, span)?;
        self.cond(test, then, rest, mode, ty, span)
    }

    /// Integer and Boolean matches: the conditional tree of A1 §6.2.
    fn match_tree(&mut self, st: &Term, sty: &Ty, arms: &[SpecArm], k: usize, mode: Mode, ty: &Ty, span: Span) -> R<Term> {
        let p = self.p;
        let Some(arm) = arms.get(k) else {
            // A wildcard-free word match ends in the raw-carrier default.
            return if mode == Mode::Prop { Ok(Term::False) } else { default_term(p, ty, span) };
        };
        let boolean = is_bool(p, sty);
        let has_wild = arms.iter().any(|a| a.pattern == SpecPattern::Wildcard);
        let test = match &arm.pattern {
            SpecPattern::Wildcard => return self.render(&arm.body, mode),
            // A wildcard-free exhaustive Boolean match: the final arm is the terminal branch.
            SpecPattern::Bool(_) if boolean && !has_wild && k + 1 == arms.len() => {
                return self.render(&arm.body, mode)
            }
            SpecPattern::Bool(b) => eq(st.clone(), if *b { Term::BTrue } else { Term::BFalse }),
            SpecPattern::Int(n) => {
                let v = parse_int(n).ok_or_else(|| shape(span, format!("integer pattern `{n}`")))?;
                eq(st.clone(), Term::Int(v))
            }
            _ => return Err(shape(span, "constructor pattern on an integer or Boolean")),
        };
        let then = self.render(&arm.body, mode)?;
        let rest = self.match_tree(st, sty, arms, k + 1, mode, ty, span)?;
        self.cond(test, then, rest, mode, ty, span)
    }
}

/// [0.2] A type with `Box` and `Shared` removed (they are erased, A1 §11.1), then its scalar
/// base.
pub(crate) fn peel<'a>(p: &'a Program, t: &'a Ty) -> &'a Ty {
    match t.base(p) {
        Ty::Box(e) | Ty::Shared(e) => peel(p, e),
        other => other,
    }
}

/// Nest opened binders around a body: `∀ x : C, g → body` / `∃ x : C, g ∧ body`.
pub(crate) fn close_quantifier(exists: bool, opened: Vec<(Bv, Carrier, Option<Term>)>, body: Term) -> Term {
    let mut t = body;
    for (bv, c, guard) in opened.into_iter().rev() {
        t = match (exists, guard) {
            (false, Some(g)) => Term::Forall(bv, c, Box::new(imp(g, t))),
            (false, None) => Term::Forall(bv, c, Box::new(t)),
            (true, Some(g)) => Term::Exists(bv, c, Box::new(and(g, t))),
            (true, None) => Term::Exists(bv, c, Box::new(t)),
        };
    }
    t
}

pub(crate) fn restore(m: &mut BTreeMap<u32, Term>, id: u32, saved: Option<Term>) {
    match saved {
        Some(t) => {
            m.insert(id, t);
        }
        None => {
            m.remove(&id);
        }
    }
}

/// `MakotoPkg.m_<m>.sf_<g>`
pub(crate) fn spec_fn_term(sf: &SpecFn, span: Span) -> R<Term> {
    names::check_spec_name(&sf.name.name, span)?;
    Ok(Term::SpecFn {
        module: names::ident(&sf.name.module, "module", span)?.to_string(),
        name: sf.name.name.clone(),
    })
}

/// Whether a spec expression is a literal count (for shifts).
pub(crate) fn spec_literal(e: &Spec) -> Option<BigInt> {
    match &e.kind {
        SpecKind::Int(s) => parse_int(s),
        _ => None,
    }
}
