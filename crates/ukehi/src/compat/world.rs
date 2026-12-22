//! Reindex one Core definition environment into the comparison program. Executable bodies
//! and lemma proofs are not definitions of the comparison logic.

use makoto_base::Span;
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct World<'a> {
    pub source: &'a Program,
    pub modules: BTreeMap<String, String>,
    type_offset: u32,
    spec_offset: u32,
}

impl<'a> World<'a> {
    pub fn new(source: &'a Program, owners: &BTreeMap<String, String>, side: &str,
               type_offset: u32, spec_offset: u32) -> Result<Self, String> {
        let declarations = source.types.iter().map(TypeDef::name)
            .chain(source.consts.iter().map(|c| &c.name))
            .chain(source.spec_fns.iter().map(|f| &f.name))
            .chain(source.fns.iter().filter(|f| f.intrinsic.is_none()).map(|f| &f.name))
            .chain(source.lemmas.iter().map(|l| &l.name))
            .chain(source.examples.iter().map(|e| &e.name));
        // An empty module or one containing only transparent aliases has no Core item.
        // Its implementation file still places it in the program's module order.
        let source_modules = source.files.iter().filter_map(|path| {
            let name = path.strip_prefix("src/")?.strip_suffix(".mkt")?;
            (!name.is_empty() && !name.contains(['/', '.'])).then_some(name)
        });
        let names: BTreeSet<_> = declarations.map(|q| q.module.as_str()).chain(source_modules).collect();
        let mut modules = BTreeMap::new();
        for (k, name) in names.into_iter().enumerate() {
            if !owners.contains_key(name) {
                return Err(format!("missing {side} owner for module {name}"));
            }
            modules.insert(name.to_owned(), format!("compat_{side}_{k}"));
        }
        Ok(Self { source, modules, type_offset, spec_offset })
    }

    fn name(&self, q: &mut QName) {
        q.module = self.modules[&q.module].clone();
    }

    pub fn ty(&self, t: &mut Ty) {
        match t {
            Ty::Struct(id) | Ty::Refined(id) | Ty::Enum(id) => id.0 += self.type_offset,
            Ty::Seq(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) => self.ty(t),
            Ty::Unit | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat | Ty::Bool => {}
            // [0.2] Renumbering is total; validation refuses these types before this point.
            Ty::Box(t) | Ty::Vec(t) | Ty::Shared(t) | Ty::Mutex(t) | Ty::Atomic(t) | Ty::Task(t) | Ty::MathSet(t) => self.ty(t),
            Ty::MathMap(k, v) => {
                self.ty(k);
                self.ty(v);
            }
        }
    }

    fn binder(&self, b: &mut Binder) {
        self.ty(&mut b.ty);
        if let Some(range) = &mut b.range {
            self.spec(&mut range.0);
            self.spec(&mut range.1);
        }
    }

    fn spec(&self, s: &mut Spec) {
        use SpecKind::*;
        s.span = Span::DUMMY;
        self.ty(&mut s.ty);
        match &mut s.kind {
            Local(_) | Bound(_) | SelfValue | Result | Int(_) | Bool(_) | Unit
            | IntMin(_) | IntMax(_) | SeqEmpty | None | MapEmpty | SetEmpty => {}
            Variant(id, _, payload) => {
                id.0 += self.type_offset;
                for a in payload { self.spec(a); }
            }
            Old(e) | Lift(e) | Coerce(e) | Not(e) | Neg(e) | Field(e, _) | View(e)
            | SeqLen(e) | Repeat(e, _) | Some(e) | MapDom(e) | SetLen(e) | Tag(e) | Capacity(e) => self.spec(e),
            Binary(_, a, b) | SeqIndex(a, b) | SeqPush(a, b) | SeqConcat(a, b) | MapRemove(a, b) | MapGet(a, b)
            | SetInsert(a, b) | SetRemove(a, b) | SetContains(a, b) => {
                self.spec(a);
                self.spec(b);
            }
            SeqUpdate(a, b, c) | SeqSubrange(a, b, c) | If(a, b, c) | MapInsert(a, b, c) => {
                self.spec(a);
                self.spec(b);
                self.spec(c);
            }
            Call(id, args) => {
                id.0 += self.spec_offset;
                for a in args { self.spec(a); }
            }
            Struct(id, fields) => {
                id.0 += self.type_offset;
                for f in fields { self.spec(f); }
            }
            Machine(_, _, args) | BigBits(_, args) | Array(args) | SeqLit(args) => {
                for a in args { self.spec(a); }
            }
            Match(e, arms) => {
                self.spec(e);
                for arm in arms {
                    match &mut arm.pattern {
                        SpecPattern::Some(Option::Some(b)) => self.binder(b),
                        SpecPattern::Bind { binders, .. } => binders.iter_mut().flatten().for_each(|b| self.binder(b)),
                        SpecPattern::Some(Option::None) | SpecPattern::None | SpecPattern::Variant(_)
                        | SpecPattern::Int(_) | SpecPattern::Bool(_) | SpecPattern::Wildcard => {}
                    }
                    self.spec(&mut arm.body);
                }
            }
            Let(b, value, body) => {
                self.binder(b);
                self.spec(value);
                self.spec(body);
            }
            Forall(bs, body) | Exists(bs, body) => {
                for b in bs { self.binder(b); }
                self.spec(body);
            }
        }
    }

    fn contract(&self, locals: &mut [LocalDecl], reqs: &mut [Clause],
                ensures: &mut [Clause], measures: &mut [Spec]) {
        for l in locals {
            l.span = Span::DUMMY;
            self.ty(&mut l.ty);
        }
        for c in reqs.iter_mut().chain(ensures) {
            c.span = Span::DUMMY;
            self.spec(&mut c.prop);
        }
        for m in measures { self.spec(m); }
    }

    pub fn add_definitions(&self, p: &mut Program) {
        for mut t in self.source.types.iter().cloned() {
            match &mut t {
                TypeDef::Struct(s) => {
                    self.name(&mut s.name);
                    s.span = Span::DUMMY;
                    for f in &mut s.fields { self.ty(&mut f.ty); }
                }
                TypeDef::Enum(e) => {
                    self.name(&mut e.name);
                    e.span = Span::DUMMY;
                    for t in e.payloads.iter_mut().flatten() { self.ty(t); }
                }
                TypeDef::Refine(r) => {
                    self.name(&mut r.name);
                    r.span = Span::DUMMY;
                    self.ty(&mut r.base);
                    self.spec(&mut r.pred);
                }
            }
            p.types.push(t);
        }
        for mut c in self.source.consts.iter().cloned() {
            self.name(&mut c.name);
            c.span = Span::DUMMY;
            self.ty(&mut c.ty);
            self.spec(&mut c.value);
            p.consts.push(c);
        }
        for mut f in self.source.spec_fns.iter().cloned() {
            self.name(&mut f.name);
            f.span = Span::DUMMY;
            self.ty(&mut f.ret);
            self.contract(&mut f.locals, &mut f.requires, &mut [], &mut f.decreases);
            self.spec(&mut f.body);
            p.spec_fns.push(f);
        }
    }

    pub fn spec_id(&self, id: SpecFnId) -> SpecFnId { SpecFnId(id.0 + self.spec_offset) }

    pub fn function(&self, id: FnId) -> Func {
        let f = self.source.func(id);
        let mut contract = Func {
            name: f.name.clone(), public: f.public, test: f.test, inline_always: false, clear_registers: false, contract_cases: f.contract_cases.clone(), params: f.params.clone(),
            ret: f.ret.clone(), locals: f.locals[..f.params.len()].to_vec(),
            requires: f.requires.clone(), ensures: f.ensures.clone(), decreases: f.decreases.clone(),
            effects: f.effects.clone(), body: None, intrinsic: None, trait_contract: None, partial: f.partial, span: Span::DUMMY,
        };
        self.name(&mut contract.name);
        self.ty(&mut contract.ret);
        self.contract(&mut contract.locals, &mut contract.requires, &mut contract.ensures, &mut contract.decreases);
        contract
    }

    pub fn lemma(&self, id: LemmaId) -> Lemma {
        let l = self.source.lemma(id);
        let mut contract = Lemma {
            name: l.name.clone(), public: l.public, params: l.params.clone(), locals: l.locals[..l.params.len()].to_vec(),
            requires: l.requires.clone(), ensures: l.ensures.clone(), decreases: l.decreases.clone(),
            span: Span::DUMMY, body: l.body.as_ref().map(|_| vec![]),
        };
        self.name(&mut contract.name);
        self.contract(&mut contract.locals, &mut contract.requires, &mut contract.ensures, &mut contract.decreases);
        contract
    }

    /// The callee index is read in this world's source function table. All closed
    /// expressions already use the merged definition and type tables.
    pub fn example(&self, index: usize) -> Example {
        let mut e = self.source.examples[index].clone();
        self.name(&mut e.name);
        e.span = Span::DUMMY;
        for a in &mut e.args {
            self.spec(&mut a.before);
            if let Some(out) = &mut a.after { self.spec(out); }
        }
        if let Some(out) = &mut e.outcome { self.spec(out); }
        e
    }
}
