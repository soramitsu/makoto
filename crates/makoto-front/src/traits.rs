//! Static dispatch for non-generic traits on nominal types and integers (01 §8.5).
//! A trait declaration is never callable. A call always names the concrete
//! function record whose body and contract are checked and emitted together.

use crate::body::{ValueDef, R};
use crate::codes;
use crate::env::{Ctx, Def, Env, FnRec, Lazy, LemmaRec, LemmaSrc, SpecFnRec, Src};
use makoto_core::{IntTy, Ty, TypeId};
use makoto_syntax::ast::{self, ItemKind};
use std::collections::{BTreeMap, BTreeSet};

/// Dispatch keys do not allocate nominal Core types for primitives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Receiver {
    Nominal(TypeId),
    Int(IntTy),
}

pub(crate) struct Member<'a, T> {
    pub trait_id: usize,
    pub cx: Ctx,
    pub declaration: &'a T,
}

impl<T> Copy for Member<'_, T> {}
impl<T> Clone for Member<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

#[derive(Default)]
pub(crate) struct Traits<'a> {
    pub decls: Vec<(Src<'a>, &'a ast::TraitItem)>,
    pub methods: BTreeMap<usize, Member<'a, ast::FnItem>>,
    pub specs: BTreeMap<usize, Member<'a, ast::SpecFnItem>>,
    pub laws: BTreeMap<usize, Member<'a, ast::LemmaItem>>,
    associated: BTreeMap<(Receiver, String), Vec<(usize, Def)>>,
    implementations: BTreeMap<(Receiver, usize), usize>,
    pub trait_of: BTreeMap<usize, usize>,
    parents: Vec<BTreeSet<usize>>,
    requires_copy: BTreeSet<usize>,
    dispatch: BTreeMap<(Receiver, String), Vec<usize>>,
}

impl<'a> Env<'a> {
    /// The monomorphic member name is also its review and reference identity.
    /// Keep `FnRec.name` unqualified during method lookup.
    pub fn member_name(&self, imp: Option<usize>, name: &str) -> String {
        let Some(k) = imp else { return name.to_owned() };
        let self_ty = match self.impls[k].self_ty.done() {
            Some(Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id)) => self.type_name(*id),
            Some(Ty::Int(i)) => i.name().to_string(),
            _ => return name.to_owned(),
        };
        match self.traits.trait_of.get(&k) {
            Some(&t) => makoto_core::names::impl_method_name(&self_ty, &self.def_name(Def::Trait(t)), name),
            None => makoto_core::names::inherent_method_name(&self_ty, name),
        }
    }

    pub fn check_trait_declarations(&mut self) {
        for i in 0..self.traits.decls.len() {
            let (src, t) = self.traits.decls[i];
            if t.name.name == "Copy" {
                self.err(codes::DUPLICATE_DEFINITION, t.name.span, "Copy is a built-in bound");
            }
            let mut parents = BTreeSet::new();
            for b in &t.bounds {
                if crate::mono::copy_bound(b) {
                    self.traits.requires_copy.insert(i);
                } else if let ast::BoundKind::Trait(base) = &b.kind {
                    if let Ok(parent) = self.resolve_trait(src.ctx(), base) {
                        if parent == i {
                            self.err(codes::UNSATISFIED_BOUND, b.span, "a trait cannot extend itself");
                        }
                        parents.insert(parent);
                    }
                }
            }
            self.traits.parents.push(parents);
            let mut seen = BTreeSet::new();
            for member in &t.items {
                let Some(name) = member.kind.name() else { continue };
                if !seen.insert(&name.name) {
                    self.err(codes::DUPLICATE_MEMBER, name.span, "duplicate trait member");
                }
                if let ItemKind::Lemma(l) = &member.kind {
                    if l.clauses.iter().any(|c| matches!(c.kind, ast::ClauseKind::Decreases(_))) {
                        self.err(
                            codes::IMPL_SIGNATURE_MISMATCH,
                            l.name.span,
                            "only a law's proof can declare a measure",
                        );
                    }
                }
                let ItemKind::Fn(f) = &member.kind else { continue };
                if f.clauses.iter().any(|c| {
                    !matches!(
                        c.kind,
                        ast::ClauseKind::Requires(_) | ast::ClauseKind::Ensures(_) | ast::ClauseKind::Uses(_)
                    )
                }) {
                    self.err(
                        codes::IMPL_SIGNATURE_MISMATCH,
                        member.span,
                        "a required method declares only effects, requirements and guarantees",
                    );
                }
            }
        }
    }

    // Check after collecting all impls, so declaration order is immaterial.
    pub fn check_supertraits(&mut self) {
        for cycle in crate::shimenawa::cycles(&self.traits.parents) {
            self.err(
                codes::UNSATISFIED_BOUND,
                self.traits.decls[cycle[0]].1.name.span,
                "cycle in trait bounds",
            );
        }
        for ((id, t), k) in self.traits.implementations.clone() {
            let span = self.impls[k].imp.self_ty.span;
            if self.traits.requires_copy.contains(&t) && !self.is_copy(self.impls[k].self_ty.done().expect("resolved implementor")) {
                self.err(codes::UNSATISFIED_BOUND, span, "the trait requires Copy");
            }
            for parent in self.traits.parents[t].clone() {
                if !self.traits.implementations.contains_key(&(id, parent)) {
                    let name = self.def_name(Def::Trait(parent));
                    self.err(codes::UNSATISFIED_BOUND, span, format!("the type must also implement `{name}`"));
                }
            }
        }
    }

    pub fn extends_trait(&self, child: usize, parent: usize) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack = vec![child];
        while let Some(i) = stack.pop() {
            if i == parent {
                return true;
            }
            if seen.insert(i) {
                stack.extend(self.traits.parents[i].iter().copied());
            }
        }
        false
    }

    pub fn resolve_trait(&mut self, cx: Ctx, t: &ast::TraitRef) -> R<usize> {
        match self.resolve_item(cx, &t.path)? {
            Def::Trait(i) => Ok(i),
            _ => {
                self.err(codes::WRONG_KIND, t.span, "expected a trait");
                Err(())
            }
        }
    }

    pub fn collect_trait_impl(&mut self, k: usize, id: Receiver, fns: &[usize]) {
        let imp = self.impls[k].imp;
        let tr = imp.trait_ref.as_ref().expect("trait implementation");
        let cx = Ctx {
            module: self.impls[k].module,
            role: self.impls[k].role,
            imp: Some(k),
            instance: None,
            record: None,
        };
        let Ok(trait_id) = self.resolve_trait(cx, tr) else { return };
        // A primitive has no owning source module. Only the defining trait's
        // module can supply its impl, including the checked std definitions.
        if matches!(id, Receiver::Int(_)) && self.traits.decls[trait_id].0.module != cx.module {
            self.err(codes::ORPHAN_IMPL, tr.span, "an integer implementation must belong to the trait's module");
            return;
        }
        if self.traits.implementations.insert((id, trait_id), k).is_some() {
            self.err(codes::CONFLICTING_IMPLS, tr.span, "this trait is already implemented for this type");
            return;
        }
        self.traits.trait_of.insert(k, trait_id);
        let (src, t) = self.traits.decls[trait_id];
        self.collect_trait_logic(k, id, trait_id, Ctx { imp: Some(k), ..src.ctx() });
        let mut required = BTreeMap::new();
        for item in &t.items {
            if let ItemKind::Fn(f) = &item.kind {
                required.insert(f.name.name.as_str(), f);
            }
        }
        for &fi in fns {
            let (member, f) = self.fns[fi].head();
            let Some(declaration) = required.remove(f.name.name.as_str()) else {
                self.err(
                    codes::UNKNOWN_TRAIT_METHOD,
                    f.name.span,
                    "duplicate method or method outside this trait",
                );
                continue;
            };
            if f.body.is_none() || member.item.vis.is_pub() || member.item.attrs.iter().any(|a| a.name.name == "test") {
                self.err(
                    codes::IMPL_SIGNATURE_MISMATCH,
                    f.name.span,
                    "a trait implementation supplies a body and inherits the trait's visibility",
                );
                continue;
            }
            // The declaration's names resolve in the declaring module. Only
            // Self is supplied by the implementation, even across imports.
            self.traits.methods.insert(
                fi,
                Member {
                    trait_id,
                    cx: Ctx { imp: Some(k), ..src.ctx() },
                    declaration,
                },
            );
            self.traits.dispatch.entry((id, f.name.name.clone())).or_default().push(fi);
        }
        // A default is an ordinary body specialized once per concrete
        // implementor. Preserve declaration order and lexical scope.
        for item in &t.items {
            let ItemKind::Fn(f) = &item.kind else { continue };
            if !required.contains_key(f.name.name.as_str()) {
                continue;
            }
            if f.body.is_none() {
                self.err(
                    codes::MISSING_TRAIT_METHOD,
                    tr.span,
                    format!("missing implementation of `{}`", f.name.name),
                );
                continue;
            }
            let method = Src { item, imp: Some(k), ..src };
            let fi = self.fns.len();
            let name = f.name.name.clone();
            self.fns.push(FnRec {
                module: self.impls[k].module,
                name: name.clone(),
                decl: None,
                imp: Some((method, f)),
                sig: Lazy::Todo,
            });
            self.method_of.insert(fi, k);
            self.traits.methods.insert(
                fi,
                Member {
                    trait_id,
                    cx: method.ctx(),
                    declaration: f,
                },
            );
            self.traits.dispatch.entry((id, name)).or_default().push(fi);
        }
    }

    fn collect_trait_logic(&mut self, k: usize, id: Receiver, trait_id: usize, cx: Ctx) {
        let imp = self.impls[k].imp;
        let (_, t) = self.traits.decls[trait_id];
        let mut required = BTreeMap::new();
        for member in &t.items {
            if let Some(name) = member.kind.name().filter(|_| !matches!(member.kind, ItemKind::Fn(_))) {
                required.insert(name.name.as_str(), &member.kind);
            }
        }
        for item in &imp.items {
            if matches!(item.kind, ItemKind::Fn(_)) {
                continue;
            }
            let src = Src {
                module: self.impls[k].module,
                role: self.impls[k].role,
                item,
                imp: Some(k),
                instance: None,
            };
            let Some(n) = item.kind.name() else {
                self.err(codes::WRONG_KIND, item.span, "expected a trait member");
                continue;
            };
            if item.vis.is_pub() || !item.attrs.is_empty() {
                self.err(
                    codes::IMPL_SIGNATURE_MISMATCH,
                    item.span,
                    "a trait law or definition inherits its declaration's visibility",
                );
            }
            let name = n.name.clone();
            let def = match (required.remove(name.as_str()), &item.kind) {
                (Some(ItemKind::SpecFn(declaration)), ItemKind::SpecFn(f))
                    if f.body.is_some()
                        && f.self_param.is_none()
                        && !f.clauses.iter().any(|c| matches!(c.kind, ast::ClauseKind::Requires(_))) =>
                {
                    let i = self.spec_fns.len();
                    self.spec_fns.push(SpecFnRec {
                        src,
                        name: name.clone(),
                        f,
                        sig: Lazy::Todo,
                    });
                    self.traits.specs.insert(i, Member { trait_id, cx, declaration });
                    Def::SpecFn(i)
                }
                (Some(ItemKind::Lemma(declaration)), ItemKind::Lemma(l)) if l.self_param.is_none() => {
                    if l.body.is_none() {
                        self.err(codes::MISSING_TRAIT_LEMMA_PROOF, n.span, "a trait law must have a proof body");
                        continue;
                    }
                    let i = self.lemmas.len();
                    self.lemmas.push(LemmaRec {
                        src,
                        name: name.clone(),
                        kind: LemmaSrc::Lemma(l),
                        sig: Lazy::Todo,
                    });
                    self.traits.laws.insert(i, Member { trait_id, cx, declaration });
                    Def::Lemma(i)
                }
                _ => {
                    self.err(
                        codes::IMPL_SIGNATURE_MISMATCH,
                        item.span,
                        "unmatched or unsupported trait definition",
                    );
                    continue;
                }
            };
            self.traits.associated.entry((id, name)).or_default().push((trait_id, def));
        }
        for (name, kind) in required {
            let code = if matches!(kind, ItemKind::Lemma(_)) {
                codes::MISSING_TRAIT_LEMMA_PROOF
            } else {
                codes::MISSING_TRAIT_SPEC_FN
            };
            self.err(code, imp.self_ty.span, format!("missing implementation of `{name}`"));
        }
    }

    pub fn trait_receiver(&self, ty: &Ty) -> Option<Receiver> {
        match ty {
            Ty::Struct(id) | Ty::Enum(id) => Some(Receiver::Nominal(*id)),
            Ty::Refined(id) => self.invariant_base(*id).map(Receiver::Nominal),
            Ty::Int(i) => Some(Receiver::Int(*i)),
            _ => None,
        }
    }

    fn in_prelude(&self, t: usize) -> bool {
        let (src, tr) = self.traits.decls[t];
        self.std_cmp(src.module) && matches!(tr.name.name.as_str(), "Eq" | "Ord" | "Clone")
    }

    pub fn resolve_associated_logic(&mut self, cx: Ctx, id: Receiver, name: &ast::Ident) -> R<Option<ValueDef>> {
        let key = (id, name.name.clone());
        let Some(candidates) = self.traits.associated.get(&key) else {
            return Ok(None);
        };
        let mut found = None;
        for &(t, def) in candidates {
            if self.ns[cx.module]
                .values()
                .any(|e| matches!(e.def, Def::Trait(i) if self.extends_trait(i, t)))
                || self.in_prelude(t)
                || self.instance_has_bound(cx, id, t)
                || cx.imp.is_some_and(|k| self.traits.implementations.get(&(id, t)) == Some(&k))
            {
                if found.is_some() {
                    self.err(
                        codes::UNKNOWN_TRAIT_METHOD,
                        name.span,
                        format!("ambiguous trait member `{}`", name.name),
                    );
                    return Err(());
                }
                found = Some((t, def));
            }
        }
        let Some((t, def)) = found else { return Ok(None) };
        // In a declaration, Self names the implementation's formal trait
        // vocabulary. Its binding is independent of imports at the call site.
        if !self.via_bound(cx, id, t) && !self.check_access(cx, def, name.span) {
            return Err(());
        }
        Ok(match def {
            Def::SpecFn(i) => Some(ValueDef::SpecFn(i)),
            Def::Lemma(i) => Some(ValueDef::Lemma(i)),
            _ => unreachable!("only logical members have associated definitions"),
        })
    }

    // A call through a bound (including Self in a default) names the trait
    // interface. The concrete implementation is selected at instantiation.
    // A source dependency on the caller here would introduce a false cycle.
    fn via_bound(&self, cx: Ctx, id: Receiver, t: usize) -> bool {
        self.instance_has_bound(cx, id, t)
            || cx.imp.is_some_and(|k| {
                self.traits
                    .trait_of
                    .get(&k)
                    .is_some_and(|&child| self.traits.implementations.get(&(id, child)) == Some(&k) && self.extends_trait(child, t))
            })
    }

    pub fn implements(&mut self, ty: &Ty, trait_id: usize) -> bool {
        let Some(id) = self.trait_receiver(ty) else { return false };
        self.traits
            .implementations
            .get(&(id, trait_id))
            .is_some_and(|&k| self.impls[k].self_ty.done() == Some(ty))
    }

    pub fn resolve_method(&mut self, cx: Ctx, id: Receiver, name: &ast::Ident) -> R<Option<usize>> {
        let key = (id, name.name.clone());
        if let Some(&fi) = match id {
            Receiver::Nominal(i) => self.methods.get(&(i, name.name.clone())),
            Receiver::Int(_) => None,
        } {
            // Resolving the receiver type alone does not establish that this
            // method is visible or declared in a sealed interface.
            if !self.check_access(cx, Def::Fn(fi), name.span) {
                return Err(());
            }
            return Ok(Some(fi));
        }
        let Some(candidates) = self.traits.dispatch.get(&key) else {
            return Ok(None);
        };
        let mut found = None;
        for &fi in candidates {
            let t = self.traits.methods[&fi].trait_id;
            if self.ns[cx.module]
                .values()
                .any(|e| matches!(e.def, Def::Trait(i) if self.extends_trait(i, t)))
                || self.in_prelude(t)
                || self.instance_has_bound(cx, id, t)
            {
                if found.is_some() {
                    self.err(
                        codes::UNKNOWN_TRAIT_METHOD,
                        name.span,
                        format!("more than one trait supplies `{}`", name.name),
                    );
                    return Err(());
                }
                found = Some(fi);
            }
        }
        if let Some(fi) = found {
            if !self.via_bound(cx, id, self.traits.methods[&fi].trait_id) && !self.check_access(cx, Def::Fn(fi), name.span) {
                return Err(());
            }
        }
        Ok(found)
    }
}
