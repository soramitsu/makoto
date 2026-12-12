//! Demand-driven instantiation of functions, specifications and lemmas (01 §8.5, 03 §6.1).
//!
//! Resolution always finds the source declaration. Each concrete substitution gives it
//! one new function record, shared by signature checking, contracts and executable lowering.
//! The worklist is the tail of Env.fns. Type arguments are resolved in the caller, while
//! the declaration and body keep their own module and file-role contexts. A probe for
//! literal inference never requests a body or adds an edge to the instantiation graph.

use crate::body::{ItemCx, R};
use crate::codes;
use crate::env::{Ctx, Env, FnRec, Lazy, LemmaRec, LemmaSrc, SpecFnRec, SynthType, FIRST_USER_FN};
use crate::types::Pos;
use makoto_base::Span;
use makoto_core::{names, Effect, FnId, LemmaId, Program, SpecFnId, Ty};
use makoto_syntax::ast::{self, GenericArg, GenericParamKind as Param, TypeKind as T};
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod logical;
mod records;

const MAX_DEPTH: usize = 64;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Argument {
    Type(Ty),
    Length(u32),
}

type Bindings = Vec<(String, Argument)>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Template {
    Exec(usize),
    Spec(usize),
    Lemma(usize),
}

struct Instance {
    source: Template,
    // Index in the corresponding front-end table. Worklist order can interleave
    // concrete functions, spec functions and lemmas.
    record: usize,
    args: Bindings,
    // All templates on paths to this instance, including its own. Propagate new paths
    // even when the target was already demanded, so sharing cannot hide recursion or depth.
    ancestors: BTreeSet<Template>,
    depth: usize,
    calls: BTreeSet<usize>,
}

#[derive(Default)]
pub(crate) struct Mono {
    pub enabled: bool,
    pub source_count: usize,
    pub spec_count: usize,
    pub lemma_count: usize,
    // Template rows have no Core ID. The remaining rows keep demand order
    // until logical::finalize assigns canonical declaration positions.
    spec_templates: Vec<usize>,
    lemma_templates: Vec<usize>,
    /// Final user-function position -> Env.fns record. Templates have no Core entry.
    pub order: Vec<usize>,
    instances: Vec<Instance>,
    // Lookup only. Neither the worklist nor the emitted program iterates this table.
    known: HashMap<(Template, Bindings), usize>,
    probe: Option<Bindings>,
    record_args: BTreeMap<usize, Lazy<(Bindings, usize)>>,
    active_records: usize,
    // Dependency order of concrete records, with the number of synthesized
    // types already available at the time the substitution was completed.
    record_order: Vec<(usize, usize)>,
    // Trait ids by template and parameter position. Resolved once in the
    // declaring scope, never looked up in a caller's namespace.
    bounds: BTreeMap<Template, Vec<Vec<usize>>>,
}

fn parameter(p: &ast::GenericParam) -> (&str, bool, bool) {
    match &p.kind {
        Param::Type { name, bounds } => (&name.name, false, bounds.iter().any(copy_bound)),
        Param::Const { name } => (&name.name, true, false),
    }
}

pub(crate) fn supported_bound(bound: &ast::Bound) -> bool {
    matches!(&bound.kind, ast::BoundKind::Trait(t) if t.args.is_none())
}

pub(crate) fn copy_bound(bound: &ast::Bound) -> bool {
    matches!(&bound.kind, ast::BoundKind::Trait(t) if t.path.prefix.is_none() && t.path.name.name == "Copy" && t.args.is_none())
}

impl FnRec<'_> {
    pub fn template(&self) -> bool {
        let (src, f) = self.head();
        src.instance.is_none() && f.generics.is_some()
    }
}

impl<'a> Env<'a> {
    fn resolve_bounds(&mut self, cx: Ctx, g: Option<&ast::Generics>) -> Vec<Vec<usize>> {
        let mut out = vec![];
        for p in g.into_iter().flat_map(|g| &g.params) {
            let mut ids = vec![];
            if let Param::Type { bounds, .. } = &p.kind {
                for b in bounds.iter().filter(|b| !copy_bound(b)) {
                    if let ast::BoundKind::Trait(t) = &b.kind {
                        if let Ok(id) = self.resolve_trait(cx, t) {
                            ids.push(id);
                        }
                    }
                }
            }
            out.push(ids);
        }
        out
    }

    pub fn instance_has_bound(&self, cx: Ctx, id: crate::traits::Receiver, trait_id: usize) -> bool {
        let Some(inst) = cx.instance.and_then(|n| self.mono.instances.get(n)) else { return false };
        inst.args.iter().zip(&self.mono.bounds[&inst.source]).any(|((_, arg), ids)| {
            let base = match arg {
                Argument::Type(t) => self.trait_receiver(t),
                _ => None,
            };
            base == Some(id) && ids.iter().any(|&t| self.extends_trait(t, trait_id))
        })
    }

    /// Check the binder list even if the template is never instantiated.
    pub fn collect_generics(&mut self) {
        self.mono.source_count = self.fns.len();
        self.mono.spec_count = self.spec_fns.len();
        self.mono.lemma_count = self.lemmas.len();
        if !self.v02() {
            return;
        }
        for i in 0..self.fns.len() {
            let rec = &self.fns[i];
            let (src, f) = rec.head();
            let imp = rec.imp;
            let decl = rec.decl;
            let bounds = self.resolve_bounds(src.ctx(), f.generics.as_ref());
            if let (Some((_, d)), Some((body_src, b))) = (decl, imp) {
                let params = |f: &ast::FnItem| {
                    f.generics
                        .iter()
                        .flat_map(|g| &g.params)
                        .map(|p| {
                            let (name, length, copy) = parameter(p);
                            (name.to_owned(), length, copy)
                        })
                        .collect::<Vec<_>>()
                };
                if params(d) != params(b) || bounds != self.resolve_bounds(body_src.ctx(), b.generics.as_ref()) {
                    self.err(codes::DECL_MISMATCH, b.name.span, "generic parameters and bounds must match the contract declaration");
                }
            }
            let Some(g) = &f.generics else { continue };
            self.mono.enabled = true;
            self.mono.bounds.insert(Template::Exec(i), bounds);
            if src.imp.is_some() || f.self_param.is_some() {
                self.err(makoto_syntax::codes::Unsupported::Generics.code(), g.span, "generic methods are not supported yet");
            }
            if src.module == 0 && f.name.name == "main" {
                self.err(codes::BAD_MAIN, g.span, "the entry point cannot be generic");
            }
            if decl.iter().chain(imp.iter()).any(|(s, _)| s.item.attrs.iter().any(|a| a.name.name == "test")) {
                self.err(codes::BAD_TEST, g.span, "a test must be monomorphic");
            }
            if imp.is_none() {
                self.err(codes::DECL_WITHOUT_BODY, f.name.span, "generic function declaration without an implementation");
            }
            self.check_parameters(src.ctx(), g);
        }
        for i in 0..self.spec_fns.len() {
            let rec = &self.spec_fns[i];
            let Some(g) = &rec.f.generics else { continue };
            self.collect_logic(Template::Spec(i), rec.src.ctx(), g);
            self.mono.spec_templates.push(i);
        }
        for i in 0..self.lemmas.len() {
            let rec = &self.lemmas[i];
            let LemmaSrc::Lemma(l) = rec.kind else { continue };
            let Some(g) = &l.generics else { continue };
            self.collect_logic(Template::Lemma(i), rec.src.ctx(), g);
            self.mono.lemma_templates.push(i);
        }
    }

    fn collect_logic(&mut self, source: Template, cx: Ctx, g: &ast::Generics) {
        if cx.imp.is_some() {
            self.err(makoto_syntax::codes::Unsupported::Generics.code(), g.span, "generic trait members are not supported yet");
        }
        self.mono.enabled = true;
        let bounds = self.resolve_bounds(cx, Some(g));
        self.mono.bounds.insert(source, bounds);
        self.check_parameters(cx, g);
    }

    fn check_parameters(&mut self, cx: Ctx, g: &ast::Generics) {
        let mut seen = BTreeSet::new();
        for p in &g.params {
            let (name, _, _) = parameter(p);
            if !seen.insert(name) || self.lookup_local_ns(cx.module, name).is_some() || self.is_module(name) {
                self.err(codes::DUPLICATE_MEMBER, p.span, format!("generic parameter `{name}` conflicts with another name"));
            }
        }
    }

    pub fn spec_template(&self, i: usize) -> bool {
        self.mono.spec_templates.binary_search(&i).is_ok()
    }

    pub fn lemma_template(&self, i: usize) -> bool {
        self.mono.lemma_templates.binary_search(&i).is_ok()
    }

    pub fn spec_id(&self, i: usize) -> SpecFnId {
        debug_assert!(!self.spec_template(i));
        SpecFnId((i - self.mono.spec_templates.partition_point(|&t| t < i)) as u32)
    }

    pub fn lemma_id(&self, i: usize) -> LemmaId {
        debug_assert!(!self.lemma_template(i));
        LemmaId((i - self.mono.lemma_templates.partition_point(|&t| t < i)) as u32)
    }

    fn substitution(&self, cx: Ctx, path: &ast::Path) -> Option<&Argument> {
        if path.prefix.is_some() {
            return None;
        }
        let bindings = match (cx.record, cx.instance) {
            (Some(idx), _) => &self.mono.record_args.get(&idx)?.done()?.0,
            (_, Some(instance)) if instance == self.mono.instances.len() => self.mono.probe.as_ref()?,
            (_, Some(instance)) => &self.mono.instances[instance].args,
            _ => return None,
        };
        bindings.iter().find(|(name, _)| *name == path.name.name).map(|(_, arg)| arg)
    }

    pub fn type_argument(&mut self, cx: Ctx, path: &ast::Path) -> Option<R<Ty>> {
        match self.substitution(cx, path)? {
            Argument::Type(t) => Some(Ok(t.clone())),
            Argument::Length(_) => {
                self.err(codes::NOT_A_TYPE, path.span, "an array length is not a type");
                Some(Err(()))
            }
        }
    }

    pub fn length_argument(&self, cx: Ctx, path: &ast::Path) -> Option<u32> {
        match self.substitution(cx, path)? {
            Argument::Length(n) => Some(*n),
            _ => None,
        }
    }

    fn bind_explicit(&mut self, cx: Ctx, decl: &ast::Generics, args: &ast::GenericArgs) -> R<Bindings> {
        if args.args.len() != decl.params.len() {
            self.err(
                codes::WRONG_TYPE_ARGUMENT_COUNT,
                args.span,
                format!("expected {} generic arguments, got {}", decl.params.len(), args.args.len()),
            );
            return Err(());
        }
        let mut bindings = Vec::new();
        for (p, a) in decl.params.iter().zip(&args.args) {
            let (name, length, _) = parameter(p);
            let arg = match (length, a) {
                (false, GenericArg::Type(t)) => Argument::Type(self.resolve_type(cx, t)?),
                (true, GenericArg::Const(e)) => Argument::Length(self.eval_array_len(cx, e)?),
                (true, GenericArg::Type(ast::Type { kind: T::Path(p), span })) => {
                    // A bare name in a turbofish is parsed as a type even for a const.
                    let e = ast::Expr { kind: ast::ExprKind::Path(p.clone()), span: *span };
                    Argument::Length(self.eval_array_len(cx, &e)?)
                }
                _ => {
                    self.err(codes::TYPE_MISMATCH, args.span, format!("wrong kind of generic argument for `{name}`"));
                    return Err(());
                }
            };
            bindings.push((name.to_string(), arg));
        }
        Ok(bindings)
    }

    fn check_bindings(&mut self, source: Template, g: &ast::Generics, bindings: &Bindings, span: Span) -> R<()> {
        for (j, (p, (_, a))) in g.params.iter().zip(bindings).enumerate() {
            if let Argument::Type(t) = a {
                if !self.check_formation(t, if matches!(source, Template::Exec(_)) { Pos::Exec } else { Pos::Spec }, span) {
                    return Err(());
                }
                for trait_id in self.mono.bounds[&source][j].clone() {
                    if !self.implements(t, trait_id) {
                        let name = self.def_name(crate::env::Def::Trait(trait_id));
                        self.err(codes::UNSATISFIED_BOUND, span, format!("`{}` does not implement `{name}`", self.ty_str(t)));
                        return Err(());
                    }
                }
                if parameter(p).2 && !self.is_copy(t) {
                    self.err(codes::UNSATISFIED_BOUND, span, format!("`{}` is not Copy", self.ty_str(t)));
                    return Err(());
                }
            }
        }
        Ok(())
    }

    /// Record an actual call, never an inference probe. Direct recursion at the very
    /// same instance is handled by the ordinary decreases and call-graph checks.
    fn demand(&mut self, source: Template, args: Bindings, parent: Option<usize>, span: Span) -> R<usize> {
        let key = (source, args);
        // Check before enqueuing. A rejected polymorphic call must not add another
        // body to the worklist, even when elaboration continues to collect errors.
        if let Some(from) = parent {
            let caller = &self.mono.instances[from];
            if caller.source == source && caller.args == key.1 {
                return Ok(caller.record);
            }
            if caller.ancestors.contains(&source) || caller.depth == MAX_DEPTH {
                self.err(codes::INSTANTIATION_LIMIT, span, "polymorphic recursion or an instantiation chain deeper than 64");
                return Err(());
            }
        }
        let next = self.mono.instances.len();
        let index = *self.mono.known.entry(key.clone()).or_insert(next);
        if index == next {
            let specialize = |src: crate::env::Src<'a>| crate::env::Src { instance: Some(index), ..src };
            let record = match source {
                Template::Exec(i) => {
                    let rec = &self.fns[i];
                    let at = self.fns.len();
                    self.fns.push(FnRec {
                        module: rec.module,
                        name: rec.name.clone(),
                        decl: rec.decl.map(|(src, f)| (specialize(src), f)),
                        imp: rec.imp.map(|(src, f)| (specialize(src), f)),
                        sig: Lazy::Todo,
                    });
                    at
                }
                Template::Spec(i) => {
                    let rec = &self.spec_fns[i];
                    let at = self.spec_fns.len();
                    self.spec_fns.push(SpecFnRec { src: specialize(rec.src), name: rec.name.clone(), f: rec.f, sig: Lazy::Todo });
                    at
                }
                Template::Lemma(i) => {
                    let rec = &self.lemmas[i];
                    let at = self.lemmas.len();
                    self.lemmas.push(LemmaRec { src: specialize(rec.src), name: rec.name.clone(), kind: rec.kind, sig: Lazy::Todo });
                    at
                }
            };
            self.mono.instances.push(Instance { source, record, args: key.1, depth: 1, ancestors: BTreeSet::from([source]), calls: BTreeSet::new() });
        }
        if let Some(from) = parent.filter(|&from| from != index) {
            if self.mono.instances[from].calls.insert(index) && !self.mono.propagate(from, index) {
                self.err(codes::INSTANTIATION_LIMIT, span, "polymorphic recursion or an instantiation chain deeper than 64");
                return Err(());
            }
        }
        Ok(self.mono.instances[index].record)
    }
}

impl Mono {
    fn propagate(&mut self, from: usize, to: usize) -> bool {
        let mut edges = vec![(from, to)];
        while let Some((from, to)) = edges.pop() {
            let parent = &self.instances[from];
            let depth = parent.depth + 1;
            if depth > MAX_DEPTH || parent.ancestors.contains(&self.instances[to].source) {
                return false;
            }
            let ancestors = parent.ancestors.clone();
            let target = &mut self.instances[to];
            let old = target.ancestors.len();
            target.ancestors.extend(ancestors);
            if target.depth < depth || old != target.ancestors.len() {
                target.depth = target.depth.max(depth);
                edges.extend(target.calls.iter().map(|&next| (to, next)));
            }
        }
        true
    }
}

/// Collect constraints only where the shapes agree. This never authorizes a conversion.
/// The ordinary typed call still checks every argument, mode, borrow and effect.
fn infer(env: &Env, formal: &ast::Type, actual: &Ty, known: &mut BTreeMap<String, Argument>) {
    match (&formal.kind, actual) {
        (T::Path(p), _) if p.prefix.is_none() => {
            known.entry(p.name.name.clone()).or_insert_with(|| Argument::Type(actual.clone()));
        }
        (T::Ref { referent, .. }, _) => infer(env, referent, actual, known),
        (T::SliceRef { elem, .. }, Ty::Slice(t) | Ty::Array(t, _) | Ty::Vec(t) | Ty::Seq(t))
        | (T::Option(elem), Ty::Option(t))
        | (T::Seq(elem), Ty::Seq(t) | Ty::Slice(t) | Ty::Array(t, _)) => infer(env, elem, t, known),
        (T::Array { elem, len }, Ty::Array(t, n)) => {
            infer(env, elem, t, known);
            if let ast::ExprKind::Path(p) = &len.kind {
                if p.prefix.is_none() {
                    known.entry(p.name.name.clone()).or_insert(Argument::Length(*n));
                }
            }
        }
        (T::Tuple(ts), Ty::Struct(id)) => {
            if let Some(SynthType::Tuple(xs)) = env.synth_of(*id) {
                for (t, x) in ts.iter().zip(xs) {
                    infer(env, t, x, known);
                }
            }
        }
        (T::Instance { path, args }, _) if path.prefix.is_none() => {
            let components: &[&Ty] = match (path.name.name.as_str(), actual) {
                ("Result", Ty::Enum(id)) => match env.synth_of(*id) {
                    Some(SynthType::Result(a, b)) => &[a, b],
                    _ => return,
                },
                ("Vec", Ty::Vec(t))
                | ("Box", Ty::Box(t))
                | ("Shared", Ty::Shared(t))
                | ("Mutex", Ty::Mutex(t))
                | ("Task", Ty::Task(t))
                | ("Atomic", Ty::Atomic(t)) => &[t],
                _ => return,
            };
            for (arg, ty) in args.args.iter().zip(components) {
                if let GenericArg::Type(t) = arg {
                    infer(env, t, ty, known);
                }
            }
        }
        _ => {}
    }
}

impl ItemCx<'_, '_> {
    fn bind_call(
        &mut self,
        source: Template,
        args: Option<&ast::GenericArgs>,
        actual: impl Iterator<Item = Option<Ty>>,
        hint: Option<&Ty>,
        span: Span,
    ) -> R<Bindings> {
        let (name, g, params, ret) = match source {
            Template::Exec(i) => {
                let f = self.env.fns[i].head().1;
                (&f.name.name, &f.generics, &f.params, f.ret.as_ref())
            }
            Template::Spec(i) => {
                let f = self.env.spec_fns[i].f;
                (&f.name.name, &f.generics, &f.params, Some(&f.ret))
            }
            Template::Lemma(i) => {
                let LemmaSrc::Lemma(l) = self.env.lemmas[i].kind else { unreachable!("generic axiom") };
                (&l.name.name, &l.generics, &l.params, None)
            }
        };
        let item = name;
        let g = g.as_ref().expect("generic item");
        let bindings = if let Some(args) = args {
            self.env.bind_explicit(self.cx, g, args)?
        } else {
            let mut known = BTreeMap::new();
            for (p, ty) in params.iter().zip(actual) {
                if let Some(t) = ty {
                    infer(self.env, &p.ty, &t, &mut known);
                }
            }
            if let (Some(ret), Some(t)) = (ret, hint) {
                infer(self.env, ret, t, &mut known);
            }
            let mut out = Vec::new();
            for p in &g.params {
                let (name, length, _) = parameter(p);
                let Some(arg) = known.remove(name).filter(|a| matches!(a, Argument::Length(_)) == length) else {
                    self.err(
                        codes::CANNOT_INFER_TYPE_ARGUMENTS,
                        span,
                        format!("cannot infer `{name}` of `{item}`"),
                    );
                    return Err(());
                };
                out.push((name.to_owned(), arg));
            }
            out
        };
        self.env.check_bindings(source, g, &bindings, span)?;
        Ok(bindings)
    }

    fn call_arguments(&mut self, source: usize, c: &ast::Call, hint: Option<&Ty>) -> R<Bindings> {
        let actual = if c.generics.is_none() { c.args.iter().map(|a| self.exec_synth(&a.expr)).collect::<Vec<_>>() } else { Vec::new() };
        self.bind_call(Template::Exec(source), c.generics.as_deref(), actual.into_iter(), hint, c.callee.span)
    }

    /// Probe the return type without interning an instance. In particular, a probe of
    /// nested calls cannot choose a specialization before an expected type is available.
    pub fn probe_call(&mut self, source: usize, c: &ast::Call) -> Option<Ty> {
        self.env.quiet += 1;
        let result = self.call_arguments(source, c, None).ok().and_then(|bindings| {
            let (src, f) = self.env.fns[source].head();
            let mut cx = src.ctx();
            cx.instance = Some(self.env.mono.instances.len());
            self.env.mono.probe = Some(bindings);
            let ret = match &f.ret {
                Some(t) => self.env.resolve_type(cx, t).ok(),
                None => Some(Ty::Unit),
            };
            self.env.mono.probe = None;
            ret
        });
        self.env.quiet -= 1;
        result
    }

    pub fn instance_for_call(&mut self, source: usize, c: &ast::Call, hint: Option<&Ty>) -> R<usize> {
        let args = self.call_arguments(source, c, hint)?;
        self.env.demand(Template::Exec(source), args, self.cx.instance, c.callee.span)
    }

    fn spec_arguments(&mut self, source: usize, c: &ast::Call, hint: Option<&Ty>) -> R<Bindings> {
        let actual = if c.generics.is_none() { c.args.iter().map(|a| self.spec_synth(&a.expr)).collect::<Vec<_>>() } else { Vec::new() };
        self.bind_call(Template::Spec(source), c.generics.as_deref(), actual.into_iter(), hint, c.callee.span)
    }

    pub fn probe_spec(&mut self, source: usize, c: &ast::Call) -> Option<Ty> {
        self.env.quiet += 1;
        let result = self.spec_arguments(source, c, None).ok().and_then(|bindings| {
            let rec = &self.env.spec_fns[source];
            let mut cx = rec.src.ctx();
            let ret = &rec.f.ret;
            cx.instance = Some(self.env.mono.instances.len());
            self.env.mono.probe = Some(bindings);
            let ty = self.env.resolve_type(cx, ret).ok();
            self.env.mono.probe = None;
            ty
        });
        self.env.quiet -= 1;
        result
    }

    pub fn instance_for_spec(&mut self, source: usize, c: &ast::Call, hint: Option<&Ty>) -> R<usize> {
        let args = self.spec_arguments(source, c, hint)?;
        self.env.demand(Template::Spec(source), args, self.cx.instance, c.callee.span)
    }

    pub fn instance_for_lemma(&mut self, source: usize, c: &ast::LemmaCall) -> R<usize> {
        let actual: Vec<_> = c.args.iter().map(|a| self.spec_synth(&a.expr)).collect();
        let args = self.bind_call(Template::Lemma(source), None, actual.into_iter(), None, c.callee.span)?;
        self.env.demand(Template::Lemma(source), args, self.cx.instance, c.callee.span)
    }

    pub fn instance_for_example(&mut self, source: usize, e: &ast::ExampleItem) -> R<usize> {
        let actual: Vec<_> = e.args.iter().map(|a| self.spec_synth(&a.before.expr)).collect();
        let hint = e.outcome.as_ref().and_then(|o| self.spec_synth(&o.value.expr));
        let args = self.bind_call(Template::Exec(source), None, actual.into_iter(), hint.as_ref(), e.callee.span)?;
        self.env.demand(Template::Exec(source), args, None, e.callee.span)
    }
}

/// Give instances their canonical names, then replace every provisional call target with
/// its final index. Declaration order is stable even if a later caller requests an earlier
/// template. Optional intrinsics have provisional ids counting down from u32::MAX.
pub(crate) fn finalize(env: &mut Env, program: &mut Program, charged: &mut Vec<BTreeSet<Effect>>) {
    if !env.mono.enabled {
        return;
    }
    let first = FIRST_USER_FN as usize;
    for inst in &env.mono.instances {
        let args: Vec<_> = inst
            .args
            .iter()
            .map(|(_, a)| match a {
                Argument::Type(t) => names::canonical_type(program, t),
                Argument::Length(n) => n.to_string(),
            })
            .collect();
        match inst.source {
            Template::Exec(source) => env.fns[inst.record].name = names::instance_name(&env.fns[source].name, &args),
            Template::Spec(source) => {
                let i = env.spec_id(inst.record).index();
                program.spec_fns[i].name.name = names::instance_name(&env.spec_fns[source].name, &args);
            }
            Template::Lemma(source) => {
                let i = env.lemma_id(inst.record).index();
                program.lemmas[i].name.name = names::instance_name(&env.lemmas[source].name, &args);
            }
        }
    }

    logical::finalize(env, program);
    let mut users: Vec<_> = env
        .mono
        .order
        .iter()
        .copied()
        .zip(program.fns.drain(first..first + charged.len()))
        .zip(charged.drain(..))
        .map(|((record, mut f), effects)| {
            let origin = if let Some(i) = env.fns[record].head().0.instance {
                f.name.name.clone_from(&env.fns[record].name);
                let Template::Exec(source) = env.mono.instances[i].source else { unreachable!("function instance") };
                source
            } else {
                record
            };
            (origin, record, f, effects)
        })
        .collect();
    users.sort_by(|a, b| (a.0, &a.2.name.name).cmp(&(b.0, &b.2.name.name)));
    env.mono.order.clear();
    let mut ids = vec![None; env.fns.len()];
    for (_, record, f, effects) in users {
        ids[record] = Some(Env::fn_id(env.mono.order.len()));
        env.mono.order.push(record);
        program.fns.push(f);
        charged.push(effects);
    }
    let remap = |f: FnId| {
        if f.index() < first {
            f
        } else if f.index() - first < ids.len() {
            ids[f.index() - first].expect("a call always resolves to a concrete function")
        } else {
            Env::fn_id(charged.len() + (u32::MAX - f.0) as usize)
        }
    };
    program.entry = program.entry.map(remap);
    for e in &mut program.examples {
        e.callee = remap(e.callee);
    }
    for f in &mut program.fns {
        if let Some(body) = &mut f.body {
            rewrite_calls(body, &remap);
        }
    }
}

/// The `from` function of `impl From<from> for to`, if the linked program has one other than
/// the reflexive impl (which the caller handles: `?` with equal error types needs no call).
/// Stub: no trait table yet, so no impl.
pub(crate) fn from_impl(_env: &mut Env, _from: &Ty, _to: &Ty) -> Option<FnId> {
    None
}

/// Remap the executable function IDs of every call, spawn and lock callback in
/// `block`, including nested statements. Use this after reordering the Core
/// function table or inserting test harnesses before its intrinsic records.
/// Callers remap the program entry point and example callees separately.
pub fn rewrite_calls(block: &mut [makoto_core::Stmt], id: &impl Fn(FnId) -> FnId) {
    use makoto_core::{Callee, StmtKind};
    for statement in block {
        match &mut statement.kind {
            StmtKind::Call { callee: Callee::Fn(f), .. } | StmtKind::Spawn { callee: f, .. } | StmtKind::WithLock { callee: f, .. } => *f = id(*f),
            StmtKind::If { then_block, else_block, .. } | StmtKind::While { head: then_block, body: else_block, .. } => {
                rewrite_calls(then_block, id);
                rewrite_calls(else_block, id);
            }
            StmtKind::Switch { arms, .. } => arms.iter_mut().for_each(|a| rewrite_calls(&mut a.body, id)),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests;
