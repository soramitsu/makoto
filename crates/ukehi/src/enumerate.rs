//! Obligation enumeration: every item, in the canonical order of ch. 04 §1.3, with
//! identities, and the assumption ledger of ch. 04 §2.12.

use crate::model::*;
use crate::names::{self, shape, R, U_DUP_ID};
use crate::render::*;
use crate::symex::*;
use crate::term::*;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use makoto_validate::pretty;
use std::collections::{BTreeMap, BTreeSet};

/// Enumerate every obligation of a program (ch. 04 §1–§2) under rules version 1.
///
/// The program is first checked with [`makoto_validate::validate_partial`]; its diagnostics
/// are returned unchanged when it is rejected. The list is total and ordered: items in Core
/// definition order — refinement types, constants, spec functions, lemmas (axioms included),
/// functions, examples (constants raise none) — and within an item its declaration obligations, then its body's
/// obligations by site (each statement's in the order of its rule), then a lemma's
/// conclusions. A console intrinsic contributes its result type and any obligations at its
/// call site. `read_byte` uses the ordinary call rule with a fresh well-formed result and no
/// postcondition, so every byte or clean EOF remains possible at each read.
pub fn enumerate(p: &Program) -> Result<Obligations, Vec<Diagnostic>> {
    enumerate_with(p, Rules::V1)
}

/// Enumerate every obligation of a program under the given rule version (ch. 04 §1–§2, §9).
///
/// - [`Rules::V1`] (manifest `0.1.0`): exactly the 0.1 behaviour. An external host record
///   anywhere in the linked Core is refused with `U0006`, and any 0.2 construct with `U0002`.
/// - [`Rules::V2`]: the three rules of ch. 04 §9.12 replace `U0006`: every intrinsic record
///   needs its `std::intrinsics` contract (`U0007`), host contracts follow H1–H6 (`U0008`),
///   and goals are generated per function, so an unused dependency function that calls a
///   host operation no longer blocks the program.
pub fn enumerate_with(p: &Program, rules: Rules) -> Result<Obligations, Vec<Diagnostic>> {
    makoto_validate::validate_partial(p)?;
    admit(p, rules)?;
    enumerate_validated_with(p, rules).map_err(|d| vec![d])
}

/// The rule-version gate that precedes goal generation.
pub(crate) fn admit(p: &Program, rules: Rules) -> Result<(), Vec<Diagnostic>> {
    match rules {
        Rules::V1 => {
            let external: BTreeSet<_> = p.fns.iter().filter_map(|f| match f.intrinsic {
                Some(Intrinsic::Host(op)) if op.needs_external_runtime() => Some(op.name()),
                _ => None,
            }).collect();
            if !external.is_empty() {
                return Err(vec![Diagnostic::error(
                    names::U_CHECKED_ONLY,
                    Span::DUMMY,
                    format!("compiler proof rules are missing for external host operations: {}", external.into_iter().collect::<Vec<_>>().join(", ")),
                )]);
            }
            if let Some((span, what)) = crate::profile::first_02_construct(p) {
                return Err(vec![shape(span, format!("{what}: not supported by rules version 1"))]);
            }
            Ok(())
        }
        Rules::V2 => crate::contracts::check(p),
    }
}

struct ItemOut {
    item: String,
    kind: ItemKind,
    /// The function or lemma whose ledger dependence applies.
    deps_of: Option<Callable>,
    drafts: Vec<Draft>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Callable {
    Fn(FnId),
    Lemma(LemmaId),
}

fn item_name(q: &QName, span: Span) -> R<String> {
    names::ident(&q.module, "module", span)?;
    names::ident(&q.name, "item", span)?;
    Ok(q.to_string())
}

/// The item component of a function's identities. [0.2] Under rules version 2 an instance or
/// synthetic function is named by its canonical name (ch. 04 §9.13, ch. 03 §6.1), so that
/// adding or removing other items never changes its identities. A function's name never
/// reaches the logic, so no Lean escaping is involved.
fn fn_item_name(q: &QName, span: Span, rules: Rules) -> R<String> {
    if rules == Rules::V2 && !names::is_ident(&q.name) {
        names::ident(&q.module, "module", span)?;
        if !names::is_canonical_item(&q.name) {
            return Err(Diagnostic::error(names::U_IDENT, span, format!("function `{}` has neither an identifier nor a canonical instance name", q.name.escape_debug()))
                .with_note("canonical names are those of ch. 03 §6.1: `f<u64>`, `<T as m::Tr>::m`, `T::m`, `f::{closure#0}`, `{fn#…}::call`"));
        }
        return Ok(q.to_string());
    }
    item_name(q, span)
}

fn example_name(q: &QName, span: Span) -> R<String> {
    names::ident(&q.module, "module", span)?;
    let k = q.name.strip_prefix("@example").unwrap_or("");
    if k.is_empty() || !k.chars().all(|c| c.is_ascii_digit()) || k.starts_with('0') {
        return Err(shape(span, format!("example name `{}` is not `@example<k>`", q.name)));
    }
    Ok(q.to_string())
}

/// Goal generation for a program that passed the validator and [`admit`].
pub(crate) fn enumerate_validated_with(p: &Program, rules: Rules) -> R<Obligations> {
    let _bounds = crate::render::SliceBounds::enter(p, rules);
    let cases = if let Some(f) = p.fns.iter().find(|f| !f.contract_cases.is_empty()) {
        if rules != Rules::V2 {
            return Err(Diagnostic::error(names::U_CONTRACT_CASE, f.span, "contract cases and models require rules 2"));
        }
        Some(makoto_interp::CheckedCases::check(p)
            .map_err(|(span, err)| Diagnostic::error(names::U_CONTRACT_CASE, span, err))?)
    } else { None };
    let mut items: Vec<ItemOut> = Vec::new();
    for t in &p.types {
        if let TypeDef::Refine(r) = t {
            items.push(ItemOut { item: item_name(&r.name, r.span)?, kind: ItemKind::RefinementType, deps_of: None, drafts: refinement_type(p, r)? });
        }
    }
    // Constants raise no obligations: the front end evaluates and checks them; `Program.consts`
    // is informational only, and uses arrive inlined with ordinary `Coerce` nodes.
    for (i, sf) in p.spec_fns.iter().enumerate() {
        items.push(ItemOut { item: fn_item_name(&sf.name, sf.span, rules)?, kind: ItemKind::SpecFn, deps_of: None, drafts: spec_fn(p, SpecFnId(i as u32), sf)? });
    }
    for (i, l) in p.lemmas.iter().enumerate() {
        let id = LemmaId(i as u32);
        let kind = if l.is_axiom() { ItemKind::Axiom } else { ItemKind::Lemma };
        let deps_of = if l.is_axiom() { None } else { Some(Callable::Lemma(id)) };
        items.push(ItemOut { item: fn_item_name(&l.name, l.span, rules)?, kind, deps_of, drafts: lemma(p, id, l)? });
    }
    for (i, f) in p.fns.iter().enumerate() {
        if f.intrinsic.is_some() {
            continue;
        }
        let id = FnId(i as u32);
        items.push(ItemOut { item: fn_item_name(&f.name, f.span, rules)?, kind: ItemKind::Function, deps_of: Some(Callable::Fn(id)), drafts: function(p, id, f, cases.as_ref())? });
    }
    for ex in &p.examples {
        items.push(ItemOut { item: example_name(&ex.name, ex.span)?, kind: ItemKind::Example, deps_of: None, drafts: example(p, ex)? });
    }

    let (ledger, deps) = ledger(p)?;
    let mut list = Vec::new();
    let mut seen = BTreeSet::new();
    for it in items {
        let depends_on = it.deps_of.and_then(|c| deps.get(&c).cloned()).unwrap_or_default();
        let mut drafts = it.drafts;
        drafts.sort_by_key(|d| d.key); // stable: raise order within a key
        let mut counters: BTreeMap<(Option<u32>, Class), u32> = BTreeMap::new();
        for d in drafts {
            let site = match d.key {
                Key::Site(s) => Some(s),
                Key::Decl | Key::End => None,
            };
            let n = counters.entry((site, d.class)).or_insert(0);
            *n += 1;
            let id = match site {
                Some(s) => format!("{}#s{s}.{}.{n}", it.item, d.class.as_str()),
                None => format!("{}#d.{}.{n}", it.item, d.class.as_str()),
            };
            if !seen.insert(id.clone()) {
                return Err(Diagnostic::error(U_DUP_ID, d.span, format!("two obligations have the identity `{id}`")));
            }
            list.push(Obligation {
                id,
                class: d.class,
                item: it.item.clone(),
                item_kind: it.kind,
                site: site.map(Site),
                span: d.span,
                description: d.description,
                hint: d.hint,
                depends_on: depends_on.clone(),
                goal: d.goal,
            });
        }
    }
    Ok(Obligations { list, ledger, rules })
}

// -------------------------------------------------------------------------------------------
// Items

/// A refinement type: the definedness of its predicate over an arbitrary base value `self0`
/// under the base's `wf` (ch. 04 §2.9).
fn refinement_type(p: &Program, r: &RefineDef) -> R<Vec<Draft>> {
    let mut ex = Exec::new(p, &[], This::Other);
    let mut st = State::new(0);
    let bv = ex.open(&mut st, "self0".into(), carrier(p, &r.base, r.span)?, format!("an arbitrary value of the base of `{}`", r.name));
    ex.wf_fact(&mut st, &r.base, &bv.var(), "well-formedness of the base value", r.span)?;
    let mut env = Env::for_self(bv.var());
    ex.wd_top(&mut st, &mut env, &r.pred, Key::Decl)?;
    Ok(ex.drafts)
}

/// The entry state of an item: version 0 of every parameter, then their nontrivial `wf`.
fn entry_state(ex: &mut Exec, params: &[LocalId], span: Span) -> R<State> {
    let mut st = State::new(ex.locals.len());
    for prm in params {
        ex.alloc_at(&mut st, *prm, 0, "entry value", span)?;
    }
    for prm in params {
        let d = ex.locals.get(prm.index()).ok_or_else(|| shape(span, "parameter out of range"))?;
        let v = st.cur[prm.index()].clone().ok_or_else(|| shape(span, "parameter without a value"))?;
        let origin = format!("well-formedness of parameter `{}`", names::local_source(&d.origin));
        ex.wf_fact(&mut st, &d.ty, &v, &origin, span)?;
    }
    ex.entry = st.cur.clone();
    Ok(st)
}

/// Add the `requires` clauses as facts.
fn assume_requires(ex: &Exec, st: &mut State, requires: &[Clause]) -> R<()> {
    for (j, req) in requires.iter().enumerate() {
        let env = ex.env(st);
        let t = Rn::new(ex.p, &env, false).prop(&req.prop)?;
        st.fact(t, format!("requires clause {}", j + 1));
    }
    Ok(())
}

/// The declaration obligations of a contract (ch. 04 §2.9): each `requires` under the
/// parameters' `wf` and the earlier clauses; each `ensures` under the complete precondition,
/// the `wf` of an arbitrary outcome (`r0`, then version 1 of each `&mut` parameter), the
/// equation that each final `&mut` slice referent has its entry length (formal order), and
/// the earlier clauses; then the measure under the complete precondition.
#[allow(clippy::too_many_arguments)]
fn contract(
    p: &Program,
    locals: &[LocalDecl],
    params: &[(LocalId, ParamMode)],
    ret: &Ty,
    requires: &[Clause],
    ensures: &[Clause],
    decreases: &[Spec],
    implementation: Option<&Func>,
    span: Span,
) -> R<Vec<Draft>> {
    let mut ex = Exec::new(p, locals, This::Other);
    let ids: Vec<LocalId> = params.iter().map(|(l, _)| *l).collect();
    let mut st = entry_state(&mut ex, &ids, span)?;
    for (j, req) in requires.iter().enumerate() {
        let mut env = ex.env(&st);
        ex.wd_top(&mut st, &mut env, &req.prop, Key::Decl)?;
        let t = Rn::new(p, &env, false).prop(&req.prop)?;
        st.fact(t, format!("requires clause {}", j + 1));
    }
    // §9.6. The implementation must admit *every* trait input, even if the
    // implementation's own precondition would make its body unreachable.
    if let Some(f) = implementation {
        for req in &f.requires {
            let claim = Rn::new(p, &ex.env(&st), false).prop(&req.prop)?;
            ex.raise(&st, Key::Decl, Class::ImplContract, req.span,
                format!("the trait precondition implies this requirement of `{}`", f.name), None, claim);
        }
    }
    let pre = st.clone();
    // An arbitrary well-formed outcome.
    let mut out = pre.clone();
    let r0 = if *ret != Ty::Unit {
        let bv = ex.open(&mut out, "r0".into(), carrier(p, ret, span)?, "an arbitrary result".into());
        ex.wf_fact(&mut out, ret, &bv.var(), "well-formedness of the result", span)?;
        Some(bv.var())
    } else {
        None
    };
    let mut finals = Vec::new();
    for (l, mode) in params {
        if *mode == ParamMode::RefMut {
            let v = ex.alloc_at(&mut out, *l, 1, "an arbitrary final referent", span)?;
            let d = &locals[l.index()];
            ex.wf_fact(&mut out, &d.ty, &v, &format!("well-formedness of the final referent of `{}`", names::local_source(&d.origin)), span)?;
            finals.push((*l, v));
        }
    }
    // An admissible outcome preserves the length of every `&mut` slice referent (ch. 04
    // §2.9); for an array referent the length is already part of its `wf`.
    for (l, v) in &finals {
        let d = &locals[l.index()];
        if matches!(d.ty, Ty::Slice(_)) {
            let entry = ex.entry[l.index()].clone().ok_or_else(|| shape(span, "`&mut` parameter without an entry value"))?;
            out.fact(eq(seq_len(v.clone()), seq_len(entry)), format!("the final referent of `{}` keeps its entry length", names::local_source(&d.origin)));
        }
    }
    if let Some(f) = implementation {
        // Start with the arbitrary outcome *before* adding any trait postconditions.
        // A stronger body result cannot rescue a weaker advertised guarantee.
        let mut refinement = out.clone();
        let mut env = ex.env(&refinement);
        env.result = r0.clone();
        for (j, ens) in f.ensures.iter().enumerate() {
            let fact = Rn::new(p, &env, false).prop(&ens.prop)?;
            refinement.fact(fact, format!("implementation ensures clause {}", j + 1));
        }
        for ens in ensures {
            let claim = Rn::new(p, &env, false).prop(&ens.prop)?;
            ex.raise(&refinement, Key::Decl, Class::ImplContract, ens.span,
                format!("the postcondition of `{}` implies this trait guarantee", f.name), None, claim);
        }
    }
    for (j, ens) in ensures.iter().enumerate() {
        let mut env = ex.env(&out);
        env.result = r0.clone();
        ex.wd_top(&mut out, &mut env, &ens.prop, Key::Decl)?;
        let t = Rn::new(p, &env, false).prop(&ens.prop)?;
        out.fact(t, format!("ensures clause {}", j + 1));
    }
    let mut m = pre;
    for d in decreases {
        let mut env = ex.env(&m);
        ex.wd_top(&mut m, &mut env, d, Key::Decl)?;
    }
    Ok(ex.drafts)
}

/// A spec function (ch. 04 §2.9): `requires` definedness, the measure and the body under the
/// complete domain, for a recursive one a `termination` goal per syntactic self-call, then
/// the result obligation iff `wf_ret(body)` is not `True`.
fn spec_fn(p: &Program, id: SpecFnId, sf: &SpecFn) -> R<Vec<Draft>> {
    let mut ex = Exec::new(p, &sf.locals, This::Other);
    let mut st = entry_state(&mut ex, &sf.params, sf.span)?;
    for (j, req) in sf.requires.iter().enumerate() {
        let mut env = ex.env(&st);
        ex.wd_top(&mut st, &mut env, &req.prop, Key::Decl)?;
        let t = Rn::new(p, &env, false).prop(&req.prop)?;
        st.fact(t, format!("requires clause {}", j + 1));
    }
    for d in &sf.decreases {
        let mut env = ex.env(&st);
        ex.wd_top(&mut st, &mut env, d, Key::Decl)?;
    }
    let mut env = ex.env(&st);
    ex.wd_top(&mut st, &mut env, &sf.body, Key::Decl)?;
    // A recursive spec function: one `termination` goal per syntactic self-call, after the
    // body's `spec_wf` goals and before the result obligation.
    if sf.recursive {
        let mut tenv = ex.env(&st);
        ex.self_calls(&mut st, &mut tenv, &sf.body, id, sf)?;
    }
    let v = Rn::new(p, &env, false).data(&sf.body)?;
    let w = wf(p, &sf.ret, &v, 0, sf.span)?;
    if !w.is_true() {
        ex.raise(&st, Key::Decl, Class::Refinement, sf.span, format!("the result of `{}` is well-formed at `{}`", sf.name, pretty::ty(p, &sf.ret)), None, w);
    }
    Ok(ex.drafts)
}

/// A lemma or axiom: its contract; for a lemma, its body and then one `lemma` obligation per
/// `ensures` clause.
fn lemma(p: &Program, id: LemmaId, l: &Lemma) -> R<Vec<Draft>> {
    let params: Vec<(LocalId, ParamMode)> = l.params.iter().map(|x| (*x, ParamMode::Value)).collect();
    let mut drafts = contract(p, &l.locals, &params, &Ty::Unit, &l.requires, &l.ensures, &l.decreases, None, l.span)?;
    if let Some(body) = &l.body {
        let mut ex = Exec::new(p, &l.locals, This::Lemma(id));
        let mut st = entry_state(&mut ex, &l.params, l.span)?;
        assume_requires(&ex, &mut st, &l.requires)?;
        let end = ex.steps(st, body)?;
        let env = ex.env(&end);
        for (j, ens) in l.ensures.iter().enumerate() {
            let claim = Rn::new(p, &env, false).prop(&ens.prop)?;
            ex.raise(&end, Key::End, Class::Lemma, ens.span, format!("ensures clause {} of lemma `{}`", j + 1, l.name), None, claim);
        }
        drafts.extend(ex.drafts);
    }
    Ok(drafts)
}

/// A function: its contract, then its body (ch. 04 §2.5).
fn function(p: &Program, id: FnId, f: &Func, cases: Option<&makoto_interp::CheckedCases<'_>>) -> R<Vec<Draft>> {
    let params: Vec<(LocalId, ParamMode)> = f.params.iter().map(|x| (x.local, x.mode)).collect();
    let mut drafts = contract(p, &f.locals, &params, &f.ret, &f.requires, &f.ensures, &f.decreases, None, f.span)?;
    if let Some(t) = &f.trait_contract {
        // Signature refinements already follow from wf. Never grant an
        // implementation requirement as a premise based on its origin tag.
        drafts.extend(contract(p, &f.locals, &params, &f.ret, &t.requires, &t.ensures, &[], Some(f), f.span)?);
    }
    let body = f.body.as_ref().ok_or_else(|| shape(f.span, "a function without a body"))?;
    let mut ex = Exec::new(p, &f.locals, This::Fn(id));
    // Pins in every reachable declaration have already been checked. Test
    // functions retain the independent concrete projection rule.
    if cases.is_some() && !f.test {
        ex.enable_models();
    }
    let ids: Vec<LocalId> = params.iter().map(|(l, _)| *l).collect();
    let mut st = entry_state(&mut ex, &ids, f.span)?;
    assume_requires(&ex, &mut st, &f.requires)?;
    if ex.block(st, body)?.is_some() {
        return Err(shape(f.span, format!("a path through `{}` ends without `return`", f.name)));
    }
    if let Some(cases) = cases {
        crate::contract_cases::strengthen(&mut ex, id, cases)?;
    }
    drafts.extend(ex.drafts);
    Ok(drafts)
}

/// An example (ch. 04 §2.10): the definedness of its expressions, then — with no
/// hypotheses — the well-formedness of the entry tuple and outcome, each `requires` clause,
/// and the (negated) conjunction of the `ensures` clauses.
pub(crate) fn example(p: &Program, x: &Example) -> R<Vec<Draft>> {
    let f = p.fns.get(x.callee.index()).ok_or_else(|| shape(x.span, "example of a missing function"))?;
    let mut ex = Exec::new(p, &f.locals, This::Other);
    let mut st = State::new(f.locals.len());
    let mut env = Env::default();
    if x.args.len() != f.params.len() {
        return Err(shape(x.span, "example with the wrong number of arguments"));
    }
    for a in &x.args {
        ex.wd_top(&mut st, &mut env, &a.before, Key::Decl)?;
        if let Some(after) = &a.after {
            ex.wd_top(&mut st, &mut env, after, Key::Decl)?;
        }
    }
    if let Some(o) = &x.outcome {
        ex.wd_top(&mut st, &mut env, o, Key::Decl)?;
    }
    let rn = |e: &Spec| Rn::new(p, &env, false).data(e);
    let mut before = vec![None; f.locals.len()];
    let mut after = before.clone();
    let mut wf_parts = Vec::new();
    let mut referent_parts = Vec::new();
    for (prm, a) in f.params.iter().zip(&x.args) {
        let ty = &f.locals[prm.local.index()].ty;
        let b = rn(&a.before)?;
        wf_parts.push(wf(p, ty, &b, 0, x.span)?);
        before[prm.local.index()] = Some(b.clone());
        after[prm.local.index()] = Some(b.clone());
        if prm.mode == ParamMode::RefMut {
            let o = rn(a.after.as_ref().ok_or_else(|| shape(x.span, "`&mut` argument without an outcome"))?)?;
            referent_parts.push(wf(p, ty, &o, 0, x.span)?);
            if matches!(ty.base(p), Ty::Array(..) | Ty::Slice(_)) {
                referent_parts.push(eq(seq_len(o.clone()), seq_len(b)));
            }
            after[prm.local.index()] = Some(o);
        }
    }
    let out = match &x.outcome {
        Some(o) => Some(rn(o)?),
        None => None,
    };
    if let Some(o) = &out {
        wf_parts.push(wf(p, &f.ret, o, 0, x.span)?);
    }
    wf_parts.extend(referent_parts);
    let shown = format!("example of `{}`", f.name);
    ex.raise(&st, Key::Decl, Class::Example, x.span, format!("{shown}: the arguments and outcome are well-formed"), None, conj(wf_parts));
    let cenv = Env { cur: before.clone(), old: before.clone(), ..Env::default() };
    for (j, req) in f.requires.iter().enumerate() {
        let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
        ex.raise(&st, Key::Decl, Class::Example, x.span, format!("{shown}: requires clause {} holds", j + 1), None, claim);
    }
    let oenv = Env { cur: after, old: before, result: out, ..Env::default() };
    let mut ens = Vec::new();
    for e in &f.ensures {
        ens.push(Rn::new(p, &oenv, false).prop(&e.prop)?);
    }
    let all = conj_keep(ens);
    let (claim, what) = if x.positive { (all, "admits") } else { (not(all), "forbids") };
    ex.raise(&st, Key::Decl, Class::Example, x.span, format!("{shown}: the contract {what} this outcome"), None, claim);
    Ok(ex.drafts)
}

// -------------------------------------------------------------------------------------------
// The assumption ledger (ch. 04 §2.12)

fn walk_ghost<'a>(k: &'a GhostKind, site: Site, span: Span, f: &mut dyn FnMut(&'a GhostKind, Site, Span)) {
    f(k, site, span);
    let mut steps = |gs: &'a [GhostStmt]| {
        for g in gs {
            walk_ghost(&g.kind, g.site, g.span, f);
        }
    };
    match k {
        GhostKind::AssertBy { steps: s, .. } | GhostKind::AssertForall { steps: s, .. } => steps(s),
        GhostKind::If { then_steps, else_steps, .. } => {
            steps(then_steps);
            steps(else_steps);
        }
        GhostKind::Match { arms, .. } => {
            for a in arms {
                steps(&a.steps);
            }
        }
        _ => {}
    }
}

fn walk_stmts<'a>(b: &'a [Stmt], fs: &mut dyn FnMut(&'a StmtKind), fg: &mut dyn FnMut(&'a GhostKind, Site, Span)) {
    for s in b {
        fs(&s.kind);
        match &s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                walk_stmts(then_block, fs, fg);
                walk_stmts(else_block, fs, fg);
            }
            StmtKind::Switch { arms, .. } => {
                for a in arms {
                    walk_stmts(&a.body, fs, fg);
                }
            }
            StmtKind::While { head, body, .. } => {
                walk_stmts(head, fs, fg);
                walk_stmts(body, fs, fg);
            }
            StmtKind::Ghost(k) => walk_ghost(k, s.site, s.span, fg),
            _ => {}
        }
    }
}

/// The ledger, and for every function and lemma the ledger entries it depends on.
fn ledger(p: &Program) -> R<(Vec<LedgerEntry>, BTreeMap<Callable, Vec<String>>)> {
    let mut entries: Vec<LedgerEntry> = Vec::new();
    // Direct dependencies and callees of each function and lemma.
    let mut direct: BTreeMap<Callable, BTreeSet<String>> = BTreeMap::new();
    let mut calls: BTreeMap<Callable, BTreeSet<Callable>> = BTreeMap::new();
    let axiom_id = |l: &Lemma| -> String { l.name.to_string() };

    let mut scan = |me: Callable, item: &str, locals: &[LocalDecl], stmts: Option<&[Stmt]>, steps: Option<&[GhostStmt]>, entries: &mut Vec<LedgerEntry>| {
        let mut d = BTreeSet::new();
        let mut c = BTreeSet::new();
        let mut fcalls = BTreeSet::new();
        let mut on_ghost = |k: &GhostKind, site: Site, span: Span| match k {
            GhostKind::Assume { prop } => {
                let id = format!("{item}#s{}", site.0);
                entries.push(LedgerEntry { kind: LedgerKind::Assume, id: id.clone(), span, statement: pretty::spec(p, locals, prop) });
                d.insert(id);
            }
            GhostKind::LemmaCall { lemma, .. } => {
                if let Some(l) = p.lemmas.get(lemma.index()) {
                    if l.is_axiom() {
                        d.insert(axiom_id(l));
                    } else {
                        c.insert(Callable::Lemma(*lemma));
                    }
                }
            }
            _ => {}
        };
        let mut on_stmt = |k: &StmtKind| {
            if let StmtKind::Call { callee: Callee::Fn(f), .. } = k {
                if p.fns.get(f.index()).is_some_and(|g| g.intrinsic.is_none()) {
                    fcalls.insert(Callable::Fn(*f));
                }
            }
        };
        if let Some(b) = stmts {
            walk_stmts(b, &mut on_stmt, &mut on_ghost);
        }
        if let Some(gs) = steps {
            for g in gs {
                walk_ghost(&g.kind, g.site, g.span, &mut on_ghost);
            }
        }
        c.extend(fcalls);
        c.remove(&me);
        direct.insert(me, d);
        calls.insert(me, c);
    };

    // Ledger order: lemma table (each axiom, then the assumes of each lemma body), then the
    // function table (assumes in site order) — the order in which items are enumerated.
    for (i, l) in p.lemmas.iter().enumerate() {
        let me = Callable::Lemma(LemmaId(i as u32));
        if l.is_axiom() {
            let statement = format!(
                "axiom {}: requires [{}] ensures [{}]",
                l.name,
                l.requires.iter().map(|c| pretty::spec(p, &l.locals, &c.prop)).collect::<Vec<_>>().join("; "),
                l.ensures.iter().map(|c| pretty::spec(p, &l.locals, &c.prop)).collect::<Vec<_>>().join("; ")
            );
            entries.push(LedgerEntry { kind: LedgerKind::Axiom, id: axiom_id(l), span: l.span, statement });
        }
        scan(me, &l.name.to_string(), &l.locals, None, l.body.as_deref(), &mut entries);
    }
    for (i, f) in p.fns.iter().enumerate() {
        if f.intrinsic.is_some() {
            continue;
        }
        scan(Callable::Fn(FnId(i as u32)), &f.name.to_string(), &f.locals, f.body.as_deref(), None, &mut entries);
    }

    let order: BTreeMap<&str, usize> = entries.iter().enumerate().map(|(i, e)| (e.id.as_str(), i)).collect();
    let mut memo: BTreeMap<Callable, BTreeSet<String>> = BTreeMap::new();
    fn close(
        c: Callable,
        direct: &BTreeMap<Callable, BTreeSet<String>>,
        calls: &BTreeMap<Callable, BTreeSet<Callable>>,
        memo: &mut BTreeMap<Callable, BTreeSet<String>>,
        stack: &mut Vec<Callable>,
    ) -> BTreeSet<String> {
        if let Some(m) = memo.get(&c) {
            return m.clone();
        }
        if stack.contains(&c) {
            // The validator rejects cycles; be conservative and stop here.
            return direct.get(&c).cloned().unwrap_or_default();
        }
        stack.push(c);
        let mut acc = direct.get(&c).cloned().unwrap_or_default();
        for callee in calls.get(&c).cloned().unwrap_or_default() {
            acc.extend(close(callee, direct, calls, memo, stack));
        }
        stack.pop();
        memo.insert(c, acc.clone());
        acc
    }
    let mut out = BTreeMap::new();
    for c in direct.keys().copied().collect::<Vec<_>>() {
        let set = close(c, &direct, &calls, &mut memo, &mut Vec::new());
        let mut v: Vec<String> = set.into_iter().collect();
        v.sort_by_key(|id| order.get(id.as_str()).copied().unwrap_or(usize::MAX));
        out.insert(c, v);
    }
    Ok((entries, out))
}
