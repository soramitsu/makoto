//! `MakotoPkg/Defs.lean` (appendix A1 §1, §3, §7).

use crate::countdown::linked;
use crate::names::{self, shape, R, U_DEFS_ORDER, U_PRINT};
use crate::render::*;
use crate::term::*;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use std::collections::BTreeSet;

pub(crate) const DEFS_PROLOGUE: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n";
pub(crate) const DEFS_FOOTER: &str = "end\nend MakotoPkg\n";
pub(crate) const GOALS_PROLOGUE: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n";
pub(crate) const GOALS_FOOTER: &str = "end MakotoPkg.Goals\n";

/// Assemble a module: prologue, blocks (each ending in one LF), footer, with exactly one
/// empty line between consecutive parts (A1 §1).
pub(crate) fn module(prologue: &str, blocks: &[String], footer: &str) -> String {
    let mut out = String::from(prologue);
    for b in blocks {
        out.push('\n');
        out.push_str(b);
    }
    out.push('\n');
    out.push_str(footer);
    out
}

fn print_err(span: Span, e: PrintError) -> Diagnostic {
    Diagnostic::error(U_PRINT, span, format!("a generated term could not be printed: {}", e.0))
}

/// Named types a type refers to (structs and enums, through aggregates and refinements).
fn type_deps(p: &Program, t: &Ty, out: &mut BTreeSet<usize>, span: Span) -> R<()> {
    match t {
        Ty::Struct(id) | Ty::Enum(id) => {
            out.insert(id.index());
        }
        Ty::Refined(id) => type_deps(p, &refine_def(p, *id, span)?.base, out, span)?,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) | Ty::Option(e) => type_deps(p, e, out, span)?,
        Ty::Box(e) | Ty::Shared(e) | Ty::Vec(e) | Ty::MathSet(e) => type_deps(p, e, out, span)?,
        Ty::MathMap(k, v) => {
            type_deps(p, k, out, span)?;
            type_deps(p, v, out, span)?;
        }
        _ => {}
    }
    Ok(())
}

/// The dependency-ready order with the smallest table index first (A1 §1).
fn ready_order(n: usize, deps: &[BTreeSet<usize>], what: &str) -> R<Vec<usize>> {
    use std::cmp::Reverse;
    use std::collections::BinaryHeap;

    if deps.len() == n && deps.iter().all(BTreeSet::is_empty) {
        return Ok((0..n).collect());
    }
    let mut users = vec![Vec::new(); n];
    let mut pending = vec![0usize; n];
    let mut ready = BinaryHeap::new();
    for (i, row) in deps.iter().take(n).enumerate() {
        for &d in row {
            // Carrier recursion is checked separately. spec_order rejects
            // self edges before calling us.
            if d == i {
                continue;
            }
            let Some(dependents) = users.get_mut(d) else {
                return Err(Diagnostic::error(U_DEFS_ORDER, Span::DUMMY, format!("the {what} reference a missing declaration")));
            };
            dependents.push(i);
            pending[i] += 1;
        }
        if pending[i] == 0 {
            ready.push(Reverse(i));
        }
    }
    // A newly ready declaration can precede every one already waiting.
    let mut order = Vec::with_capacity(n);
    while let Some(Reverse(i)) = ready.pop() {
        order.push(i);
        for &user in &users[i] {
            pending[user] -= 1;
            if pending[user] == 0 {
                ready.push(Reverse(user));
            }
        }
    }
    if order.len() != n {
        return Err(Diagnostic::error(U_DEFS_ORDER, Span::DUMMY, format!("the {what} have no dependency-ready order (a cycle)")));
    }
    Ok(order)
}

/// Validate the same dependency graph before emitting declarations and
/// before exposing equations to the native checker. Direct decreasing calls
/// have already been removed, so a self edge here must not be ignored.
pub(crate) fn spec_order(p: &Program) -> R<Vec<usize>> {
    let ns = p.spec_fns.len();
    let sdeps = makoto_validate::dependencies::spec_dependencies(p);
    for (i, deps) in sdeps.iter().enumerate() {
        if deps.contains(&i) || deps.iter().any(|j| *j >= ns) {
            return Err(Diagnostic::error(U_DEFS_ORDER, p.spec_fns[i].span,
                format!("invalid spec function dependency of `{}`: a cycle or missing declaration", p.spec_fns[i].name)));
        }
    }
    ready_order(ns, &sdeps, "spec functions")
}

/// The text of `MakotoPkg/Defs.lean`.
pub(crate) fn defs_text(p: &Program) -> R<String> {
    let mut blocks = Vec::new();
    // Phase 1: struct and enum carriers.
    let nt = p.types.len();
    let mut tdeps = vec![BTreeSet::new(); nt];
    for (i, t) in p.types.iter().enumerate() {
        if let TypeDef::Struct(s) = t {
            for f in &s.fields {
                type_deps(p, &f.ty, &mut tdeps[i], s.span)?;
            }
        }
        if let TypeDef::Enum(e) = t {
            for k in 0..e.variants.len() as u32 {
                for f in e.payload(k) {
                    type_deps(p, f, &mut tdeps[i], e.span)?;
                }
            }
        }
    }
    let mut helpers = Vec::new();
    for i in ready_order(nt, &tdeps, "struct and enum types")? {
        let id = TypeId(i as u32);
        match &p.types[i] {
            TypeDef::Struct(s) => {
                let tail = recursive::tail(p, id, s)?;
                if tail.is_none() && tdeps[i].contains(&i) {
                    return Err(shape(s.span, "a recursive type without an Option<Box<Self>> field"));
                }
                blocks.push(struct_block(p, id, s, tail.is_some())?);
                if let Some(tail) = tail {
                    helpers.push(recursive::helper(p, id, s, tail)?);
                }
            }
            TypeDef::Enum(e) if tdeps[i].contains(&i) => return Err(shape(e.span, "a recursive type through an enum")),
            TypeDef::Enum(e) if e.has_payloads() => blocks.push(payload_enum_block(p, id, e)?),
            TypeDef::Enum(e) => blocks.push(enum_block(e)?),
            TypeDef::Refine(_) => {}
        }
    }
    // A field predicate can mention constructors of other types. All carriers are now in scope.
    blocks.extend(helpers);
    // Phase 2: spec functions.
    for i in spec_order(p)? {
        blocks.push(spec_fn_block(p, &p.spec_fns[i])?);
    }
    Ok(module(DEFS_PROLOGUE, &blocks, DEFS_FOOTER))
}

fn struct_block(p: &Program, id: TypeId, s: &StructDef, recursive: bool) -> R<String> {
    let m = names::ident(&s.name.module, "module", s.span)?;
    let n = names::type_component(&s.name.name, s.origin, s.span)?;
    let mut pr = Printer::new();
    pr.push_str(&format!("structure m_{m}.T_{n} where\n"));
    for (i, f) in s.fields.iter().enumerate() {
        pr.push_str(&format!("  f_{} : ", names::field_component(s, i, s.span)?));
        pr.carrier(&carrier(p, &f.ty, s.span)?);
        pr.push_str("\n");
    }
    if recursive {
        pr.push_str(&format!("instance : DecidableEq MakotoPkg.m_{m}.T_{n} := Classical.typeDecidableEq _\n"));
    } else {
        pr.push_str("deriving DecidableEq\n");
    }
    pr.push_str(&format!("instance : Inhabited MakotoPkg.m_{m}.T_{n} :=\n  ⟨"));
    pr.term(&default_term(p, &Ty::Struct(id), s.span)?).map_err(|e| print_err(s.span, e))?;
    pr.push_str("⟩\n");
    Ok(pr.finish())
}

fn enum_block(e: &EnumDef) -> R<String> {
    let m = names::ident(&e.name.module, "module", e.span)?;
    let n = names::type_component(&e.name.name, e.origin, e.span)?;
    let mut out = format!("inductive m_{m}.T_{n} where\n ");
    let mut first = None;
    for v in &e.variants {
        let v = names::ident(v, "variant", e.span)?;
        first.get_or_insert(v);
        out.push_str(&format!(" | v_{v}"));
    }
    let first = first.ok_or_else(|| shape(e.span, "an enum without variants"))?;
    out.push_str("\nderiving DecidableEq\n");
    out.push_str(&format!("instance : Inhabited MakotoPkg.m_{m}.T_{n} := ⟨MakotoPkg.m_{m}.T_{n}.v_{first}⟩\n"));
    Ok(out)
}

/// [0.2] An enum with payloads (A1 §11.1, §11.2): the inductive with one constructor per
/// variant taking the payload carriers in order, its `Inhabited` instance (the default of
/// variant 0), the tag helper `tag_<E>` and one projector `field_<E>_<k>_<i>` per payload
/// field, which returns the carrier default on the other variants.
fn payload_enum_block(p: &Program, id: TypeId, e: &EnumDef) -> R<String> {
    let m = names::ident(&e.name.module, "module", e.span)?;
    let n = names::type_component(&e.name.name, e.origin, e.span)?;
    let full = format!("MakotoPkg.m_{m}.T_{n}");
    let mut variants = Vec::new();
    for v in &e.variants {
        variants.push(names::ident(v, "variant", e.span)?);
    }
    if variants.is_empty() {
        return Err(shape(e.span, "an enum without variants"));
    }
    let mut pr = Printer::new();
    pr.push_str(&format!("inductive m_{m}.T_{n} where\n"));
    for (k, v) in variants.iter().enumerate() {
        pr.push_str(&format!("  | v_{v}"));
        for (i, f) in e.payload(k as u32).iter().enumerate() {
            pr.push_str(&format!(" (p{i} : "));
            pr.carrier(&carrier(p, f, e.span)?);
            pr.push_str(")");
        }
        pr.push_str("\n");
    }
    pr.push_str("deriving DecidableEq\n");
    pr.push_str(&format!("instance : Inhabited {full} :=\n  ⟨"));
    pr.term(&default_term(p, &Ty::Enum(id), e.span)?).map_err(|x| print_err(e.span, x))?;
    pr.push_str("⟩\n");
    // The constructor pattern of variant `k`, naming payload `i` as `p<i>` when `keep`.
    let pat = |k: usize, keep: Option<usize>| {
        let mut s = format!("  | .v_{}", variants[k]);
        for i in 0..e.payload(k as u32).len() {
            if keep == Some(i) {
                s.push_str(&format!(" p{i}"));
            } else {
                s.push_str(" _");
            }
        }
        s
    };
    pr.push_str(&format!("def m_{m}.tag_{n} : {full} → Int\n"));
    for k in 0..variants.len() {
        pr.push_str(&format!("{} => ({k} : Int)\n", pat(k, None)));
    }
    for k in 0..variants.len() {
        for (i, f) in e.payload(k as u32).iter().enumerate() {
            pr.push_str(&format!("def m_{m}.field_{n}_{k}_{i} : {full} → "));
            pr.carrier(&carrier(p, f, e.span)?);
            pr.push_str("\n");
            pr.push_str(&format!("{} => p{i}\n", pat(k, Some(i))));
            // A wildcard alternative only where another variant exists (Lean rejects a
            // redundant alternative).
            if variants.len() > 1 {
                pr.push_str("  | _ => ");
                pr.term(&default_term(p, f, e.span)?).map_err(|x| print_err(e.span, x))?;
                pr.push_str("\n");
            }
        }
    }
    let _ = id;
    Ok(pr.finish())
}

/// Typed components shared by the canonical printer and native unfolding.
pub(crate) struct Definition {
    pub params: Vec<(Bv, Carrier, Ty)>,
    pub result: Carrier,
    pub body: Term,
    env: Env,
}

pub(crate) fn definition(p: &Program, sf: &SpecFn) -> R<Definition> {
    let span = sf.span;
    let mut env = Env::default();
    env.cur = vec![None; sf.locals.len()];
    let mut params = Vec::new();
    for prm in &sf.params {
        let d = sf.locals.get(prm.index()).ok_or_else(|| shape(span, "spec function parameter out of range"))?;
        let bv = Bv::new(names::version(&d.origin, 0, span)?);
        env.cur[prm.index()] = Some(bv.var());
        params.push((bv, carrier(p, &d.ty, span)?, d.ty.clone()));
    }
    env.old = env.cur.clone();
    let boolean = is_bool(p, &sf.ret);
    let ret_c = if boolean { Carrier::Prop } else { carrier(p, &sf.ret, span)? };
    let body = if sf.recursive {
        let b = if boolean { Rn::recursive(p, &env).prop(&sf.body)? } else { Rn::recursive(p, &env).data(&sf.body)? };
        // The domain guard: the parameters' nontrivial `wf`, then the `requires` clauses.
        let mut parts = Vec::new();
        for (bv, _, ty) in &params {
            parts.push(wf(p, ty, &bv.var(), 0, span)?);
        }
        let mut d = conj(parts);
        if !sf.requires.is_empty() {
            let mut all = if d.is_true() { Vec::new() } else { vec![d] };
            for c in &sf.requires {
                all.push(Rn::new(p, &env, false).prop(&c.prop)?);
            }
            d = conj_keep(all);
        }
        let default = if boolean { Term::False } else { default_term(p, &sf.ret, span)? };
        let g0 = Bv::new("g0");
        if d.structurally_decidable() {
            Term::Dite(g0, Box::new(d), Box::new(b), Box::new(default))
        } else {
            Term::CDite(ret_c.clone(), g0, Box::new(d), Box::new(b), Box::new(default))
        }
    } else if boolean {
        Rn::new(p, &env, false).prop(&sf.body)?
    } else {
        Rn::new(p, &env, false).data(&sf.body)?
    };
    Ok(Definition { params, result: ret_c, body, env })
}

/// The actual natural-valued components used by the canonical termination clause.
pub(crate) fn termination_components(p: &Program, sf: &SpecFn, def: &Definition) -> R<Vec<Term>> {
    sf.decreases.iter().map(|m| {
        let t = Rn::new(p, &def.env, false).data(m)?;
        Ok(Term::Proj(Box::new(infix(Op::Add, t, int(1))), "toNat".into()))
    }).collect()
}

/// In a linked countdown Lean needs the equation of the `some` branch.
/// Keep the guard, let, branches and default from the same typed declaration
/// checked by the recognizer. Only the match gains a proof binder.
fn linked_body(pr: &mut Printer, body: &Term) -> Result<(String, String), PrintError> {
    let malformed = || PrintError("unexpected linked countdown body".into());
    let Term::CDite(c, g, domain, yes, no) = body else { return Err(malformed()) };
    let Term::Let(local, ty, value, rest) = yes.as_ref() else { return Err(malformed()) };
    let Term::Match(scrutinee, arms) = rest.as_ref() else { return Err(malformed()) };
    let [(Pat::None, empty), (Pat::Some(Some(b)), step)] = arms.as_slice() else {
        return Err(malformed());
    };
    pr.push_str("@dite ");
    pr.atomic(&Term::Type(c.clone()))?;
    pr.push_str(" ");
    pr.atomic(domain)?;
    let guard = pr.open(g);
    pr.push_str(&format!(" (Classical.propDecidable _) (fun {guard} => "));
    let local_name = pr.open(local);
    pr.push_str(&format!("let {local_name} : "));
    pr.carrier(ty);
    pr.push_str(" := ");
    pr.term(value)?;
    pr.push_str("; match hbranch : ");
    pr.atomic(scrutinee)?;
    pr.push_str(" with | none => ");
    pr.atomic(empty)?;
    let payload = pr.open(b);
    pr.push_str(&format!(" | some {payload} => "));
    pr.atomic(step)?;
    pr.close(2);
    pr.push_str(&format!(") (fun {guard} => "));
    pr.term(no)?;
    pr.push_str(")");
    pr.close(1);
    Ok((guard, payload))
}

/// Recover the raw strict decrease from the active domain guard. The
/// branch equation initially mentions the synthetic match let. Its typed
/// copy exposes the original argument to `rw` by definitional equality.
fn linked_decrease(
    pr: &mut Printer, def: &Definition, link: &linked::Linked, guard: &str, payload: &str, span: Span,
) -> R<()> {
    let [_, (history, _, _)] = def.params.as_slice() else {
        return Err(shape(span, "unexpected linked countdown parameters"));
    };
    let module = names::ident(&link.measure.module, "module", span)?;
    let name = names::spec_component(&link.measure.name, span)?;
    let tail = names::ident(&link.tail, "field", span)?;
    let depth = names::ident(&link.depth, "field", span)?;
    let history_path = &link.history_path;
    let bound_path = &link.bound_path;
    pr.push_str(&format!("
decreasing_by
  refine Makoto.Termination.embedLast ?_
  have node := {guard}{history_path} {payload} hbranch
  have inv := node.2
  have bound : 0 ≤ {payload}.{depth} := node{bound_path}
  have root : "));
    pr.term(&history.var()).map_err(|e| print_err(span, e))?;
    pr.push_str(&format!(" = some {payload} := hbranch
  rw [root]
  unfold MakotoPkg.m_{module}.sf_{name}
  cases link : {payload}.{tail} <;> simp [link] at inv ⊢ <;> omega
"));
    Ok(())
}

/// A spec function definition (A1 §7).
fn spec_fn_block(p: &Program, sf: &SpecFn) -> R<String> {
    let span = sf.span;
    let m = names::ident(&sf.name.module, "module", span)?;
    let n = names::spec_component(&sf.name.name, span)?;
    let def = definition(p, sf)?;
    let Definition { params, result: ret_c, body, .. } = &def;
    let mut pr = Printer::new();
    pr.push_str(&format!("def m_{m}.sf_{n}"));
    for (bv, c, _) in params {
        let name = pr.open(bv);
        pr.push_str(&format!(" ({name} : "));
        pr.carrier(c);
        pr.push_str(")");
    }
    pr.push_str(" : ");
    pr.carrier(ret_c);
    pr.push_str(" :=\n  ");
    let linked = if sf.recursive { linked::recognize(p, sf, &def)? } else { None };
    let edge = if let Some(link) = linked {
        let (guard, payload) = linked_body(&mut pr, body).map_err(|e| print_err(span, e))?;
        Some((link, guard, payload))
    } else {
        pr.term(body).map_err(|e| print_err(span, e))?;
        None
    };
    pr.push_str("\n");
    if sf.recursive {
        let comps = termination_components(p, sf, &def)?;
        pr.push_str("termination_by ");
        if comps.len() > 1 {
            pr.push_str("(");
        }
        for (k, c) in comps.iter().enumerate() {
            if k > 0 {
                pr.push_str(", ");
            }
            pr.term(c).map_err(|e| print_err(span, e))?;
        }
        if comps.len() > 1 {
            pr.push_str(")");
        }
        if let Some((link, guard, payload)) = edge {
            linked_decrease(&mut pr, &def, &link, &guard, &payload, span)?;
        } else {
            pr.push_str("\ndecreasing_by makoto_decreasing\n");
        }
    }
    pr.close(params.len());
    Ok(pr.finish())
}

#[cfg(test)]
mod tests {
    use crate::{emit_with_jobs, enumerate_with, Rules};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};

    #[test]
    fn ready_order_reconsiders_lower_indices_and_ignores_carrier_self_edges() {
        use std::collections::BTreeSet;
        let deps = [
            BTreeSet::from([0, 1, 2]),
            BTreeSet::from([2]),
            BTreeSet::from([2]),
            BTreeSet::new(),
        ];
        assert_eq!(super::ready_order(4, &deps, "types").unwrap(), [2, 1, 0, 3]);
        assert_eq!(super::ready_order(0, &[], "types").unwrap(), Vec::<usize>::new());
    }

    #[test]
    fn ready_order_rejects_cycles_and_missing_declarations() {
        use std::collections::BTreeSet;
        let deps = [BTreeSet::new(), BTreeSet::from([0, 2]), BTreeSet::from([1])];
        let error = super::ready_order(3, &deps, "types").unwrap_err();
        assert_eq!(error.code, super::U_DEFS_ORDER);
        assert_eq!(error.span, makoto_base::Span::DUMMY);
        assert_eq!(error.message, "the types have no dependency-ready order (a cycle)");
        let missing = [BTreeSet::from([usize::MAX])];
        assert_eq!(super::ready_order(1, &missing, "types").unwrap_err().code, super::U_DEFS_ORDER);
    }

    #[test]
    fn spec_dependencies_order_predicates_hidden_in_nested_payloads() {
        use makoto_core::Ty;
        use makoto_validate::build::*;

        let mut b = ProgramBuilder::new("proofs");
        let outer = b.reserve_spec_fn();
        let helper = b.reserve_spec_fn();
        let base = Ty::Struct(b.add_struct("main", "Cell", &[("ok", Ty::Bool)], false));
        let pred = s_call(helper, vec![s_self(base.clone())], Ty::Bool);
        let r = Ty::Refined(b.add_refine("main", "Checked", base.clone(), pred));
        let payload = Ty::Box(Box::new(r));
        let packet = Ty::Enum(b.add_payload_enum("main", "Packet", &[("Empty", vec![]), ("Data", vec![payload])]));
        let nested = Ty::Shared(Box::new(Ty::Vec(Box::new(packet))));
        let mut f = SpecFnBuilder::new("main", "outer", Ty::Bool);
        let guard = s_forall(vec![f.binder("unused", nested)], s_bool(false));
        b.define_spec_fn(outer, f.finish(None, guard));
        let mut g = SpecFnBuilder::new("main", "helper", Ty::Bool);
        g.param("cell", base);
        b.define_spec_fn(helper, g.finish(None, s_bool(true)));
        let mut p = b.finish();
        makoto_validate::validate_partial(&p).unwrap();
        let text = super::defs_text(&p).unwrap();
        let (before, after) = text.split_once("def m_main.sf_outer ").unwrap();
        assert!(before.contains("def m_main.sf_helper "));
        assert!(after.contains("MakotoPkg.m_main.sf_helper"));
        crate::DefinitionBodies::from_program(&p).unwrap();

        // Without the predicate call the original index order wins the tie.
        let makoto_core::TypeDef::Refine(def) = &mut p.types[1] else { unreachable!() };
        def.pred = s_bool(true);
        let text = super::defs_text(&p).unwrap();
        assert!(text.split_once("def m_main.sf_helper ").unwrap().0.contains("def m_main.sf_outer "));
    }

    #[test]
    fn spec_dependencies_follow_range_endpoints_in_a_recursive_domain() {
        use makoto_core::{Ty, TypeDef};
        use makoto_validate::build::*;

        let mut b = ProgramBuilder::new("proofs");
        let count = b.reserve_spec_fn();
        let limit = b.add_spec_fn(SpecFnBuilder::new("main", "limit", Ty::MathInt).finish(None, s_int(3)));
        let base = Ty::Struct(b.add_struct("main", "Cell", &[("ok", Ty::Bool)], false));
        let bounded = |end| {
            let i = Locals::default().range_binder("i", s_int(0), end);
            s_forall(vec![i], s_field(s_self(base.clone()), 0, Ty::Bool))
        };
        let id = b.add_refine("main", "Checked", base.clone(), bounded(s_call(limit, vec![], Ty::MathInt)));
        let mut f = SpecFnBuilder::new("main", "count", Ty::MathInt);
        let cell = f.param("cell", Ty::Refined(id));
        let n = f.param("n", Ty::MathInt);
        let n = f.var(n);
        f.decreases(n.clone());
        let next = s_call(count, vec![f.var(cell), s_sub(n.clone(), s_int(1))], Ty::MathInt);
        b.define_spec_fn(count, f.finish(Some(count), s_if(s_gt(n, s_int(0)), next, s_int(0))));
        let mut p = b.finish();
        makoto_validate::validate_partial(&p).unwrap();
        let text = super::defs_text(&p).unwrap();
        let (before, after) = text.split_once("def m_main.sf_count ").unwrap();
        assert!(before.contains("def m_main.sf_limit "));
        assert!(after.contains("MakotoPkg.m_main.sf_limit"));

        // Only the range endpoint changes. This second self-call is in the
        // input guard, outside the checked decrease of the recursive body.
        let TypeDef::Refine(r) = &mut p.types[id.index()] else { unreachable!() };
        let self_arg = s_coerce(s_self(base.clone()), Ty::Refined(id));
        r.pred = bounded(s_call(count, vec![self_arg, s_int(0)], Ty::MathInt));
        let errors = makoto_validate::validate_partial(&p).unwrap_err();
        assert!(errors.iter().all(|d| d.code == makoto_validate::validate::E_CALL_GRAPH), "{errors:?}");
        assert_eq!(super::defs_text(&p).unwrap_err().code, super::U_DEFS_ORDER);
    }

    #[test]
    fn spec_dependencies_reject_a_hidden_self_edge_before_emission() {
        use makoto_core::{IntTy, Ty};
        use makoto_validate::build::*;

        let mut b = ProgramBuilder::new("proofs");
        let id = b.reserve_spec_fn();
        let pred = s_call(id, vec![], Ty::Bool);
        let r = Ty::Refined(b.add_refine("main", "Byte", Ty::Int(IntTy::U8), pred));
        let mut f = SpecFnBuilder::new("main", "check", Ty::Bool);
        let guard = s_forall(vec![f.binder("unused", r)], s_bool(false));
        b.define_spec_fn(id, f.finish(None, guard));
        let p = b.finish();
        assert_eq!(super::defs_text(&p).unwrap_err().code, super::U_DEFS_ORDER);
        assert_eq!(crate::DefinitionBodies::from_program(&p).unwrap_err().code, super::U_DEFS_ORDER);
    }

    const CHAIN: &str = "
        struct Link { rank: u64, next: Option<Box<Link>> }
            invariant |p| match p.next { Some(q) => q.rank < p.rank, None => true, }
        spec fn height(input: Option<Box<Link>>) -> int {
            match input { Some(t) => t.rank + 1, None => 0, }
        }
        spec fn walk(total: int, chain: Option<Box<Link>>) -> int decreases height(chain) {
            match chain { None => total, Some(piece) => walk(total, piece.next), }
        }
        fn main() {}";

    fn render(source: &str) -> String {
        let p = check_linked_package_as(
            LanguageProfile::V0_2, &[("src/main.mkt", source.as_bytes())], &Options::default(), &[],
        ).unwrap().program;
        makoto_validate::validate(&p).unwrap();
        let obs = enumerate_with(&p, Rules::V2).unwrap();
        emit_with_jobs(&p, &obs, 1).unwrap().defs
    }

    #[test]
    fn linked_decrease_uses_actual_projection_paths_and_branch() {
        let text = render(CHAIN);
        let body = text.split_once("def m_main.sf_walk ").unwrap().1;
        assert_eq!(body.matches("match hbranch : ").count(), 1);
        assert!(body.contains(":= x0_chain; match hbranch : m0 with | none => x0_total | some b0_piece =>"));
        assert!(body.contains("termination_by ((MakotoPkg.m_main.sf_height x0_chain) + (1 : Int)).toNat"));
        assert!(body.contains("have node := g0 b0_piece hbranch"));
        assert!(body.contains("have bound : 0 ≤ b0_piece.f_rank := node.1.1.1"));
        assert!(body.contains("have root : x0_chain = some b0_piece := hbranch"));
        assert!(body.contains("unfold MakotoPkg.m_main.sf_height\n  cases link : b0_piece.f_next"));
    }

    #[test]
    fn weak_link_invariant_gets_no_strict_decrease() {
        let text = render(&CHAIN.replace("q.rank < p.rank", "q.rank <= p.rank"));
        assert!(!text.contains("hbranch"));
        assert!(text.contains("decreasing_by makoto_decreasing"));
    }
}
