//! A trait declares its methods in a spec file, while the implementation
//! and associated logical definitions live together in an implementation
//! file (ch. 01 §8.5). Bind the latter definitions to the review as well.
use super::*;

/// The front end has already resolved the trait and checked its method
/// signature, including modes and effects. An inline refinement still needs
/// its own declaration unless it just restates the specialized contract.
pub(crate) fn declared_methods(env: &Env, p: &Program) -> BTreeSet<usize> {
    let mut declared = BTreeSet::new();
    for (k, &i) in env.mono.order.iter().enumerate() {
        let Some(method) = env.traits.methods.get(&i) else { continue };
        if !env.spec_defined(Def::Trait(method.trait_id)) {
            continue;
        }
        let f = p.func(Env::fn_id(k));
        if let Some(tr) = &f.trait_contract {
            // Refinement expansions come from the identical parameter and
            // return types. Compare every written clause, in order, using
            // resolved types and lexical binder positions, never source text.
            let clauses = |cs: &[Clause]| {
                let mut norm = Normalizer { p, dependencies: BTreeSet::new(), scope: Vec::new() };
                let mut bytes = Vec::new();
                for c in cs.iter().filter(|c| c.origin != ClauseOrigin::Refinement) {
                    norm.expr(&c.prop).write(&mut bytes);
                }
                bytes
            };
            if clauses(&f.requires) != clauses(&tr.requires) || clauses(&f.ensures) != clauses(&tr.ensures) {
                continue;
            }
        } else if f.requires.iter().chain(&f.ensures).any(|c| !matches!(c.origin, ClauseOrigin::SpecFile | ClauseOrigin::Refinement)) {
            continue;
        }
        declared.insert(i);
    }
    declared
}

/// The spec file digest already covers the trait declarations. Add the
/// concrete dispatch choices and their checked logical dependency graph.
/// Walk typed references, so an inlined constant contributes its value and
/// a generic call names the exact specialization. Executable and proof
/// bodies, source offsets and unrelated instances do not participate.
pub(crate) fn digest_impls(env: &Env, p: &Program, surface: &Surface) -> Result<Option<Digest>, QName> {
    let mut pending = BTreeSet::new();
    let mut instances = BTreeSet::new();
    for (&k, &t) in &env.traits.trait_of {
        if !env.def_public(Def::Trait(t)) {
            continue;
        }
        let imp = &env.impls[k];
        let receiver = imp.self_ty.done().expect("checked implementation");
        let mut norm = Normalizer { p, dependencies: BTreeSet::new(), scope: Vec::new() };
        norm.ty(receiver);
        pending.extend(norm.dependencies);
        instances.insert((env.module_name(imp.module), env.def_name(Def::Trait(t)), names::canonical_type(p, receiver)));
    }
    if instances.is_empty() {
        return Ok(None);
    }
    let mut member = |def, imp, name: &str| {
        if env.def_public(def) {
            pending.insert(QName::new(env.module_name(env.def_module(def)), env.member_name(imp, name)));
        }
    };
    for (&i, m) in &env.traits.methods {
        member(Def::Fn(i), m.cx.imp, &env.fns[i].name);
    }
    for (&i, m) in &env.traits.specs {
        member(Def::SpecFn(i), m.cx.imp, &env.spec_fns[i].name);
    }
    for (&i, m) in &env.traits.laws {
        member(Def::Lemma(i), m.cx.imp, &env.lemmas[i].name);
    }
    let mut definitions = BTreeMap::new();
    while let Some(q) = pending.pop_first() {
        if definitions.contains_key(&q) {
            continue;
        }
        let Some(d) = surface.declarations.get(&q) else { return Err(q) };
        let mut norm = Normalizer { p, dependencies: BTreeSet::new(), scope: Vec::new() };
        norm.data(&d.data);
        pending.extend(norm.dependencies);
        definitions.insert(q, d.normalized);
    }
    let mut terms: Vec<_> = instances.into_iter().map(|(module, tr, ty)| node("impl", vec![atom(module), atom(tr), atom(ty)])).collect();
    terms.extend(definitions.into_iter().map(|(q, digest)| node("definition", vec![atom(q), atom(digest)])));
    Ok(Some(node("implementations", terms).digest("typed-trait-implementations-v1")))
}
