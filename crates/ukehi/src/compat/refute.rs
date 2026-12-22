//! Decode a certificate tuple and close an existing public preservation goal.

use super::{Binder, Context, Role, Rule};
use crate::render;
use crate::term::{app1, conj_keep, not, Bid, Term};
use crate::{DefinitionBodies, Goal};
use makoto_base::Span;
use makoto_core::{IntTy, Program, Ty, TypeId, MAX_SCRATCH_BYTES};
use num_bigint::BigInt;
use serde_json::Value;
use std::cell::OnceCell;
use std::collections::BTreeMap;

// Every machine carrier fits in 39 decimal digits. Unbounded integer types get
// the larger evidence limit to keep certificate decoding bounded.
const MAX_CARRIER_DIGITS: usize = 39;
const MAX_MATH_DIGITS: usize = 1024;

/// Regenerate a closed refutation of the comparison obligation with the given full id.
/// Values follow the goal's binder order. Nominal tags use the OLD owner's qualified name.
/// The caller must independently replay the resulting obligation.
pub fn refutation(ctx: &Context, key: &str, bindings: &[Value]) -> Result<Context, String> {
    let (n, original) = ctx.obligations.get(key).ok_or("unknown comparison obligation")?;
    let entry = ctx.entries.get(n - 1).filter(|e| e.id == key).ok_or("missing entry metadata")?;
    if !entry.rule.is_public_preservation() {
        return Err("only a public preservation rule can be refuted".into());
    }
    if original.goal.binders.len() != entry.binders.len() || bindings.len() != entry.binders.len() {
        return Err(format!("expected {} bindings, received {}", entry.binders.len(), bindings.len()));
    }

    let decoder = Decoder { program: &ctx.program, names: &ctx.wire_names, defs: OnceCell::new() };
    let mut actuals = BTreeMap::new();
    let mut lengths = BTreeMap::new();
    for (index, ((meta, binder), value)) in entry.binders.iter()
        .zip(&original.goal.binders).zip(bindings).enumerate() {
        let carrier = render::carrier(&ctx.program, &meta.ty, original.span).map_err(|d| d.message)?;
        if carrier != binder.carrier {
            return Err(format!("inconsistent binder carrier at position {index}"));
        }
        let invalid = |why: String| format!("binding {index}: {why}");
        let term = decoder.value(&meta.ty, value, meta.role != Role::Base).map_err(invalid)?;
        check_length(&ctx.program, meta, &term, &mut lengths).map_err(invalid)?;
        actuals.insert(binder.bv.id, term);
    }

    // The comparison sequent includes the complete ordered prefix of facts and the
    // definedness conditions of the failing component. Prove them all from scratch.
    let mut parts: Vec<_> = original.goal.hyps.iter().map(|h| h.term.clone()).collect();
    parts.push(not(original.goal.claim.clone()));
    for part in &mut parts {
        instantiate(part, &actuals);
    }
    let mut obligation = original.clone();
    obligation.goal = Goal { binders: Vec::new(), hyps: Vec::new(), claim: conj_keep(parts) };
    obligation.description = format!("closed refutation of {}", original.description);
    let mut closed_entry = entry.clone();
    closed_entry.binders.clear();
    closed_entry.rule = Rule::Refutation;
    Ok(Context {
        program: ctx.program.clone(),
        obligations: crate::Obligations {
            list: vec![obligation],
            ledger: ctx.obligations.ledger.clone(),
            rules: ctx.obligations.rules,
        },
        entries: vec![closed_entry],
        unknown: Vec::new(),
        wire_names: ctx.wire_names.clone(),
    })
}

// Dynamic slice lengths form part of each mutable referent's frame. Keep lengths by
// parameter position, including parameters whose spelling changed between versions.
fn check_length(p: &Program, meta: &Binder, term: &Term, lengths: &mut BTreeMap<usize, usize>) -> Result<(), String> {
    if matches!(meta.ty.base(p), Ty::Slice(_)) {
        let Term::ListLit(_, elements) = term else { return Err("expected a slice value".into()) };
        match meta.role {
            Role::Entry(i) => { lengths.insert(i, elements.len()); }
            Role::Final(i) if lengths.get(&i) != Some(&elements.len()) => {
                return Err("final slice length differs from its entry length".into());
            }
            _ => {}
        }
    }
    Ok(())
}

struct Decoder<'a> {
    program: &'a Program,
    names: &'a BTreeMap<TypeId, String>,
    defs: OnceCell<Result<DefinitionBodies, String>>,
}

impl Decoder<'_> {
    fn tagged<'a>(&self, id: TypeId, value: &'a Value) -> Result<&'a Value, String> {
        let fields = value.as_array().ok_or("expected a tagged nominal value")?;
        let [tag, payload] = fields.as_slice() else { return Err("expected [type, payload]".into()) };
        let expected = self.names.get(&id).ok_or("nominal type has no OLD identity")?;
        if tag.as_str() != Some(expected.as_str()) {
            return Err(format!("expected qualified type {expected}"));
        }
        Ok(payload)
    }

    fn value(&self, ty: &Ty, value: &Value, refined_domain: bool) -> Result<Term, String> {
        let p = self.program;
        let span = Span::DUMMY;
        let carrier = |ty: &Ty| render::carrier(p, ty, span).map_err(|d| d.message);
        Ok(match ty {
            Ty::Unit if value.is_null() => Term::Unit,
            Ty::Unit => return Err("expected null for unit".into()),
            Ty::Bool => match value.as_bool() {
                Some(true) => Term::BTrue,
                Some(false) => Term::BFalse,
                None => return Err("expected a JSON boolean".into()),
            },
            Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => {
                let s = value.as_str().ok_or("expected a decimal string")?;
                let limit = if matches!(ty, Ty::Int(_)) { MAX_CARRIER_DIGITS } else { MAX_MATH_DIGITS };
                if s.strip_prefix('-').unwrap_or(s).len() > limit {
                    return Err(format!("decimal binding exceeds the {limit}-digit limit"));
                }
                let n = s.parse::<BigInt>().map_err(|_| "invalid decimal string")?;
                if n.to_string() != s {
                    return Err("noncanonical decimal string".into());
                }
                match ty {
                    Ty::Int(i) if !i.contains_big(&n) => {
                        return Err(format!("integer out of range for {i}"));
                    }
                    Ty::BigUint if n < 0.into() => return Err("negative BigUint".into()),
                    Ty::MathNat if n < 0.into() => return Err("negative nat".into()),
                    _ => {}
                }
                Term::Int(n)
            }
            Ty::Refined(id) => {
                let def = render::refine_def(p, *id, span).map_err(|d| d.message)?;
                let v = self.value(&def.base, value, refined_domain)?;
                // Correspondence ranges over a common base, which deliberately includes
                // values outside either named subset. Every other slot uses its own side's
                // predicate, still proved as part of the independent closed refutation.
                if refined_domain {
                    let claim = render::pred_claim(p, render::Pred::Named(*id), &v, span).map_err(|d| d.message)?;
                    let mut predicate = Goal { binders: vec![], hyps: vec![], claim };
                    let defs = self.defs.get_or_init(|| DefinitionBodies::from_program(p).map_err(|d| d.message));
                    defs.as_ref().map_err(Clone::clone)?.compute(&mut predicate);
                    match predicate.claim {
                        Term::True => {}
                        Term::False => return Err(format!("value outside refinement {}", def.name.name)),
                        _ => return Err(format!("cannot decide membership in refinement {}", def.name.name)),
                    }
                }
                v
            }
            Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Seq(elem) => {
                let xs = value.as_array().ok_or("expected a sequence")?;
                match ty {
                    Ty::Array(_, n) if xs.len() != *n as usize => {
                        return Err(format!("expected array length {n}"));
                    }
                    Ty::Slice(_) => {
                        let limit = if **elem == Ty::Int(IntTy::U8) { MAX_SCRATCH_BYTES } else { 65535 };
                        if xs.len() > limit as usize {
                            return Err(format!("slice length exceeds {limit}"));
                        }
                    }
                    _ => {}
                }
                Term::ListLit(carrier(elem)?, xs.iter().map(|x| self.value(elem, x, refined_domain)).collect::<Result<_, _>>()?)
            }
            Ty::Option(elem) => match value.as_array().map(Vec::as_slice) {
                Some([tag]) if tag.as_str() == Some("none") => Term::NoneLit(carrier(elem)?),
                Some([tag, payload]) if tag.as_str() == Some("some") => app1("some", self.value(elem, payload, refined_domain)?),
                _ => return Err(r#"expected ["none"] or ["some",value]"#.into()),
            },
            Ty::Enum(id) => {
                let name = self.tagged(*id, value)?.as_str().ok_or("expected a variant name")?;
                let def = render::enum_def(p, *id, span).map_err(|d| d.message)?;
                let index = def.variants.iter().position(|v| v == name).ok_or("unknown enum variant")?;
                render::variant_term(p, *id, index as u32, span).map_err(|d| d.message)?
            }
            Ty::Struct(id) => {
                let fields = self.tagged(*id, value)?.as_object().ok_or("expected a field object")?;
                let def = render::struct_def(p, *id, span).map_err(|d| d.message)?;
                if fields.len() != def.fields.len() {
                    return Err("wrong number of struct fields".into());
                }
                let mut terms = Vec::with_capacity(fields.len());
                for (index, field) in def.fields.iter().enumerate() {
                    let x = fields.get(&field.name).ok_or_else(|| format!("missing field {}", field.name))?;
                    let (name, _) = render::field_name(p, *id, index as u32, span).map_err(|d| d.message)?;
                    terms.push((name, self.value(&field.ty, x, refined_domain)?));
                }
                Term::StructLit(carrier(ty)?, terms)
            }
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) | Ty::MathMap(..) | Ty::MathSet(_) => {
                return Err("a binding of a 0.2 type: not supported by rules version 1".into())
            }
        })
    }
}

/// Every replacement is a closed literal and top-level binder identities are distinct
/// from all nested binders. Substitute by identity, including in match arms and lets.
fn instantiate(term: &mut Term, actuals: &BTreeMap<Bid, Term>) {
    let visit = |t: &mut Term| instantiate(t, actuals);
    match term {
        Term::Var(id) => {
            if let Some(actual) = actuals.get(id) { *term = actual.clone(); }
        }
        Term::App(head, args) => { visit(head); args.iter_mut().for_each(visit); }
        Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => {
            visit(a);
            visit(b);
        }
        Term::Not(t) | Term::Neg(t) | Term::BNot(t) | Term::Forall(_, _, t)
        | Term::Exists(_, _, t) | Term::Proj(t, _) => visit(t),
        Term::Ite(c, a, b) | Term::Dite(_, c, a, b) | Term::CIte(_, c, a, b)
        | Term::CDite(_, _, c, a, b) => { visit(c); visit(a); visit(b); }
        Term::Match(t, arms) => { visit(t); arms.iter_mut().for_each(|(_, arm)| visit(arm)); }
        Term::StructLit(_, fields) => fields.iter_mut().for_each(|(_, t)| visit(t)),
        Term::ListLit(_, xs) => xs.iter_mut().for_each(visit),
        Term::Const(_) | Term::Hole | Term::Ctor { .. } | Term::SpecFn { .. } | Term::Int(_)
        | Term::Nat(_) | Term::True | Term::False | Term::BTrue | Term::BFalse | Term::Unit
        | Term::Type(_) | Term::NoneLit(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Entry, Side};
    use crate::term::{eq, int, le, term_text, Bv, Carrier};
    use crate::{Class, GoalBinder, Hyp, ItemKind, Obligation, Obligations};
    use makoto_core::{EnumDef, FieldDef, QName, StructDef, TypeDef};
    use serde_json::json;

    fn context(slots: &[(Role, Ty)]) -> Context {
        let name = |name| QName::new("compat_old_0", name);
        let program = Program {
            package: "compat".into(), files: vec![],
            types: vec![
                TypeDef::Enum(EnumDef { name: name("Tag"), variants: vec!["A".into(), "B".into()], payloads: Vec::new(), origin: None, span: Span::DUMMY }),
                TypeDef::Struct(StructDef {
                    name: name("Pair"), fields: vec![
                        FieldDef { name: "first".into(), ty: Ty::Enum(TypeId(0)) },
                        FieldDef { name: "second".into(), ty: Ty::Int(IntTy::U64) },
                    ], copy: true, linear: false, origin: None, span: Span::DUMMY,
                }),
                // Exercise decoding independently of the surface restriction to scalar bases.
                TypeDef::Refine(makoto_core::RefineDef {
                    name: name("Bytes"), base: Ty::Slice(Box::new(Ty::Int(IntTy::U8))),
                    pred: makoto_validate::build::s_bool(true), span: Span::DUMMY,
                }),
            ],
            consts: vec![], fns: vec![], spec_fns: vec![], lemmas: vec![], examples: vec![], entry: None,
        };
        let mut binders = Vec::new();
        let mut metadata = Vec::new();
        for (i, (role, ty)) in slots.iter().enumerate() {
            binders.push(GoalBinder {
                bv: Bv::new(format!("x{i}")),
                carrier: render::carrier(&program, ty, Span::DUMMY).unwrap(),
                source: format!("argument {i}"),
            });
            metadata.push(Binder {
                role: *role, ty: ty.clone(),
                side: match role { Role::Final(_) | Role::Result => Side::New, _ => Side::Old },
                guards: vec![],
            });
        }
        let obligation = Obligation {
            id: "compat_old_0::f#d.postcondition.1".into(), item: "compat_old_0::f".into(),
            class: Class::Postcondition, item_kind: ItemKind::Function, span: Span::DUMMY,
            hint: None, site: None, description: "test postcondition".into(), depends_on: vec![],
            goal: Goal { binders, hyps: vec![], claim: Term::False },
        };
        Context {
            program,
            entries: vec![Entry {
                slot: None,
                id: obligation.id.clone(), key: ("pkg".into(), "m".into(), "f".into(), "fn".into()),
                rule: Rule::Outcome, binders: metadata,
            }],
            obligations: Obligations { list: vec![obligation], ledger: vec![], rules: Default::default() }, unknown: vec![],
            wire_names: [(TypeId(0), "pkg/m::Tag".into()), (TypeId(1), "pkg/m::Pair".into())].into(),
        }
    }

    fn check(ctx: &Context, values: Value) -> Result<Context, String> {
        refutation(ctx, &ctx.entries[0].id, values.as_array().unwrap())
    }

    #[test]
    fn closes_in_order_and_substitutes_by_identity_under_quantifiers() {
        let mut ctx = context(&[(Role::Entry(0), Ty::Int(IntTy::U64))]);
        let outer = ctx.obligations.list[0].goal.binders[0].bv.clone();
        let inner = Bv::new(outer.spelling());
        let goal = &mut ctx.obligations.list[0].goal;
        goal.hyps.push(Hyp { term: le(int(0), outer.var()), origin: "wf".into() });
        goal.hyps.push(Hyp { term: le(outer.var(), int(u64::MAX)), origin: "wf".into() });
        goal.claim = Term::Forall(inner.clone(), Carrier::Int, Box::new(eq(inner.var(), outer.var())));
        let closed = check(&ctx, json!(["18446744073709551615"])).unwrap();
        assert_eq!(ctx.program.to_canonical_json().unwrap(), closed.program.to_canonical_json().unwrap());
        assert_eq!(closed.obligations.list.len(), 1);
        let goal = &closed.obligations.list[0].goal;
        assert!(goal.binders.is_empty() && goal.hyps.is_empty());
        let expected = conj_keep(vec![
            le(int(0), int(u64::MAX)), le(int(u64::MAX), int(u64::MAX)),
            not(Term::Forall(inner.clone(), Carrier::Int, Box::new(eq(inner.var(), int(u64::MAX))))),
        ]);
        assert_eq!(goal.claim, expected);
        assert!(term_text(&goal.claim).is_ok());
        assert!(check(&closed, json!([])).is_err());
    }

    #[test]
    fn exact_decimal_ranges_and_wire_types() {
        let ctx = context(&[(Role::Entry(0), Ty::Int(IntTy::I8)), (Role::Result, Ty::Bool)]);
        assert!(check(&ctx, json!(["-128",true])).is_ok());
        assert!(check(&ctx, json!(["127",false])).is_ok());
        for invalid in [json!("-129"), json!("128"), json!("-0"), json!("01"), json!("+1"),
            json!("1.0"), json!("1_0"), json!(0), json!(true), Value::Null] {
            assert!(check(&ctx, json!([invalid,true])).is_err());
        }
        for invalid in [json!(["1"]), json!(["1",true, "0"]), json!(["1","false"])] {
            assert!(check(&ctx, invalid).is_err());
        }
        let ctx = context(&[(Role::Entry(0), Ty::MathNat), (Role::Result, Ty::MathInt)]);
        assert!(check(&ctx, json!(["0","-99999999999999999999999999"])).is_ok());
        assert!(check(&ctx, json!(["-1", "0"])).is_err());
        let ctx = context(&[(Role::Entry(0), Ty::BigUint), (Role::Entry(1), Ty::Int(IntTy::U128)), (Role::Result, Ty::BigInt)]);
        let large = (BigInt::from(1) << 256usize).to_string();
        assert!(check(&ctx, json!([large, u128::MAX.to_string(), format!("-{large}")])).is_ok());
        assert!(check(&ctx, json!(["0", large, "0"])).is_err());
        assert!(check(&ctx, json!(["-1", "0", "0"])).is_err());
    }

    #[test]
    fn bounds_decimal_digits_before_parsing_and_checks_tuple_length_first() {
        let ctx = context(&[(Role::Entry(0), Ty::MathInt)]);
        for sign in ["", "-"] {
            let at_limit = format!("{sign}{}", "9".repeat(1024));
            assert!(check(&ctx, json!([at_limit])).is_ok());
            let over_limit = format!("{at_limit}0");
            assert_eq!(check(&ctx, json!([over_limit])).unwrap_err(),
                       "binding 0: decimal binding exceeds the 1024-digit limit");
            assert_eq!(check(&ctx, json!([over_limit, null])).unwrap_err(),
                       "expected 1 bindings, received 2");
        }
        // A carrier is parsed up to 39 digits and refused by its range, never by its length.
        let ctx = context(&[(Role::Entry(0), Ty::Int(IntTy::U64))]);
        assert!(check(&ctx, json!([u64::MAX.to_string()])).is_ok());
        assert_eq!(check(&ctx, json!(["9".repeat(39)])).unwrap_err(), "binding 0: integer out of range for u64");
        assert_eq!(check(&ctx, json!(["9".repeat(40)])).unwrap_err(),
                   "binding 0: decimal binding exceeds the 39-digit limit");
    }

    #[test]
    fn rejects_swapped_wrongly_typed_entry_and_final_values_and_bad_shapes() {
        let byte = Ty::Int(IntTy::U8);
        let slice = Ty::Slice(Box::new(byte.clone()));
        let array = Ty::Array(Box::new(byte.clone()), 2);
        let ctx = context(&[
            (Role::Entry(0), array), (Role::Entry(1), slice.clone()), (Role::Entry(2), Ty::Bool),
            (Role::Result, Ty::Unit), (Role::Final(1), slice), (Role::Final(2), Ty::Bool),
        ]);
        let valid = json!([["0","255"], ["1"], true, null, ["2"], false]);
        assert!(check(&ctx, valid.clone()).is_ok());
        for (slot, bad) in [(0, json!(["0"])), (1, json!(["256"])), (4, json!([])), (3, json!("()"))] {
            let mut tuple = valid.clone();
            tuple[slot] = bad;
            assert!(check(&ctx, tuple).is_err());
        }
        let mut swapped = valid;
        swapped.as_array_mut().unwrap().swap(2, 4);
        assert!(check(&ctx, swapped).is_err());
    }

    #[test]
    fn refined_slice_rejects_changed_final_length_at_decoding() {
        let ty = Ty::Refined(TypeId(2));
        let ctx = context(&[(Role::Entry(0), ty.clone()), (Role::Result, Ty::Unit), (Role::Final(0), ty)]);
        assert!(check(&ctx, json!([["1"], null, ["2"]])).is_ok());
        assert_eq!(check(&ctx, json!([["1"], null, ["2","3"]])).unwrap_err(),
                   "binding 2: final slice length differs from its entry length");
    }

    #[test]
    fn nested_nominal_tags_validate_every_field_and_variant() {
        let ctx = context(&[(Role::Entry(0), Ty::Option(Box::new(Ty::Struct(TypeId(1)))))]);
        let tag = "pkg/m::Tag";
        let pair = "pkg/m::Pair";
        let good = json!([["some", [pair, {"second":"42", "first":[tag, "B"]}]]]);
        assert!(check(&ctx, good.clone()).is_ok());
        assert!(check(&ctx, json!([["none"]])).is_ok());
        assert!(check(&ctx, json!([["none",null]])).is_err());
        assert!(check(&ctx, json!([["some"]])).is_err());
        for bad in [json!(["B"]), json!([tag, "C"]), json!(["other/m::Tag", "B"]),
            json!(["pkg/compat_old_0::Tag", "B"]), json!([tag, "B", 0])] {
            let mut tuple = good.clone();
            tuple[0][1][1]["first"] = bad;
            assert!(check(&ctx, tuple).is_err());
        }
        for bad in [json!({"first":[tag, "B"]}), json!({"second":"42", "unknown":[tag, "B"]}),
            json!({"first":[tag, "B"], "second":"42", "extra":false})] {
            let mut tuple = good.clone();
            tuple[0][1][1] = bad;
            assert!(check(&ctx, tuple).is_err());
        }
    }

    #[test]
    fn auxiliary_and_narrowing_failures_do_not_refute_substitution() {
        let mut ctx = context(&[]);
        assert!(check(&ctx, json!([])).is_ok());
        for rule in [Rule::EnsuresEquivalence, Rule::Definedness] {
            ctx.entries[0].rule = rule;
            assert!(check(&ctx, json!([])).is_err());
        }
        assert!(refutation(&ctx, "missing", &[]).is_err());
    }
}
