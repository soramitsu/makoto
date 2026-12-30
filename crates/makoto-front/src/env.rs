//! The global environment of one package: every item of every module, the module namespaces
//! (ch. 01 §7: all files of a module share one namespace), imports, name resolution with
//! visibility and the sealed-interface reference rule (ch. 02 §10.1), and the lazily resolved
//! tables (types, constants, signatures) that later phases read.
//!
//! Item tables are populated in the Core order of ch. 03 §5: module order (root first, then
//! the `mod` order), then the role order of the module's files (spec, impl, proof), then
//! textual order. A function with a contract declaration is ordered by the declaration.

use crate::codes;
use crate::consts::CValue;
use crate::load::{role_slot, Loaded, ModId, ROLE_ORDER};
use makoto_base::{Diagnostic, Diagnostics, FileId, Span};
use makoto_core::{Effect, FnId, Intrinsic, ParamMode, Spec, Ty, TypeId};
use makoto_syntax::ast::{self, FileRole, Item, ItemKind};
use std::collections::{BTreeMap, BTreeSet};

/// Whether `s` is a reserved word of ch. 01 §1 (never an identifier).
pub(crate) fn is_reserved(s: &str) -> bool {
    makoto_syntax::lexer::Kw::lookup(s).is_some()
}

/// The source names of the console intrinsics (ch. 01 §6.4), in `Intrinsic` order.
pub(crate) const INTRINSIC_NAMES: [(&str, Intrinsic); 6] = [
    ("print_int", Intrinsic::PrintInt),
    ("print_uint", Intrinsic::PrintUint),
    ("print_bool", Intrinsic::PrintBool),
    ("print_str", Intrinsic::PrintStr),
    ("println", Intrinsic::Println),
    ("read_byte", Intrinsic::ReadByte),
];

pub(crate) fn intrinsic_by_name(name: &str, services: bool) -> Option<Intrinsic> {
    if let Some((_, i)) = INTRINSIC_NAMES.iter().find(|(n, _)| *n == name) {
        return Some(*i);
    }
    if !services {
        return makoto_core::HostOp::named(name).map(Intrinsic::Host);
    }
    match name {
        "print_bigint" => Some(Intrinsic::PrintBigInt),
        "print_biguint" => Some(Intrinsic::PrintBigUint),
        "print_bytes" => Some(Intrinsic::PrintBytes),
        "eprint_bytes" => Some(Intrinsic::EprintBytes),
        _ => makoto_core::HostOp::named_02(name).map(Intrinsic::Host)
            .or_else(|| makoto_core::HeapOp::named(name).map(Intrinsic::Heap))
            .or_else(|| makoto_core::SyncOp::named(name).map(Intrinsic::Sync)),
    }
}

fn reserved_operation(name: &str, services: bool) -> bool {
    intrinsic_by_name(name, services).is_some() || (services && name == "capacity")
}

/// Where a name is being resolved: the module and the role of the file the reference is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Ctx {
    pub module: ModId,
    pub role: FileRole,
    /// [0.2] The inherent `impl` block the reference is in (index in `Env::impls`).
    pub imp: Option<usize>,
    /// Concrete substitution in the monomorphisation worklist, if any.
    pub instance: Option<usize>,
    /// Generic record whose fields are being resolved, if any.
    pub record: Option<usize>,
}

/// A definition in a module namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Def {
    Fn(usize),
    Trait(usize),
    SpecFn(usize),
    Lemma(usize),
    Type(usize),
    Const(usize),
    ConstFn(usize),
}

#[derive(Clone, Debug)]
pub(crate) struct NsEntry {
    pub def: Def,
    pub span: Span,
    pub imported: bool,
}

/// A lazily computed table entry.
#[derive(Clone, Debug)]
pub(crate) enum Lazy<T> {
    Todo,
    Busy,
    Done(T),
    Failed,
}

impl<T> Lazy<T> {
    pub fn done(&self) -> Option<&T> {
        match self {
            Lazy::Done(t) => Some(t),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Src<'a> {
    pub module: ModId,
    pub role: FileRole,
    pub item: &'a Item,
    /// [0.2] The inherent `impl` block that contains the item (index in `Env::impls`).
    pub imp: Option<usize>,
    /// Concrete substitution in the monomorphisation worklist, if any.
    pub instance: Option<usize>,
}

impl Src<'_> {
    pub fn ctx(&self) -> Ctx {
        Ctx { module: self.module, role: self.role, imp: self.imp, instance: self.instance, record: None }
    }
}

/// [0.2] An inherent `impl` block (ch. 01 §8.5).
pub(crate) struct ImplRec<'a> {
    pub module: ModId,
    pub role: FileRole,
    pub imp: &'a ast::ImplItem,
    /// The `Self` type: a struct or enum defined in this package.
    pub self_ty: Lazy<Ty>,
}

pub(crate) struct FnRec<'a> {
    pub module: ModId,
    pub name: String,
    pub decl: Option<(Src<'a>, &'a ast::FnItem)>,
    pub imp: Option<(Src<'a>, &'a ast::FnItem)>,
    pub sig: Lazy<FnSig>,
}

impl<'a> FnRec<'a> {
    pub fn alloc_error_contract(&self) -> Option<Span> {
        self.decl?.0.item.attrs.iter().find(|a| a.name.name == "err_only_on_alloc_failure").map(|a| a.span)
    }

    /// The source that defines the signature and the clauses: the contract declaration if
    /// there is one, else the implementation.
    pub fn head(&self) -> (Src<'a>, &'a ast::FnItem) {
        self.decl.or(self.imp).expect("a function record has a declaration or a body")
    }
}

#[derive(Clone, Debug)]
pub(crate) struct FnSig {
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    /// Sorted, without duplicates.
    pub effects: Vec<Effect>,
    pub public: bool,
    pub test: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct ParamSig {
    /// An immutable UTF-8 loan has a byte-slice carrier and a stricter entry type.
    pub utf8: bool,
    pub name: String,
    pub span: Span,
    /// For a reference parameter, the referent type.
    pub ty: Ty,
    pub mode: ParamMode,
}

pub(crate) struct SpecFnRec<'a> {
    pub src: Src<'a>,
    pub name: String,
    pub f: &'a ast::SpecFnItem,
    pub sig: Lazy<SpecSig>,
}

#[derive(Clone, Debug)]
pub(crate) struct SpecSig {
    pub params: Vec<(String, Span, Ty)>,
    pub ret: Ty,
}

#[derive(Clone, Copy)]
pub(crate) enum LemmaSrc<'a> {
    Lemma(&'a ast::LemmaItem),
    Axiom(&'a ast::AxiomItem),
}

impl<'a> LemmaSrc<'a> {
    pub fn params(&self) -> &'a [ast::Param] {
        match self {
            LemmaSrc::Lemma(l) => &l.params,
            LemmaSrc::Axiom(a) => &a.params,
        }
    }

    pub fn clauses(&self) -> &'a [ast::Clause] {
        match self {
            LemmaSrc::Lemma(l) => &l.clauses,
            LemmaSrc::Axiom(a) => &a.clauses,
        }
    }
}

pub(crate) struct LemmaRec<'a> {
    pub src: Src<'a>,
    pub name: String,
    pub kind: LemmaSrc<'a>,
    pub sig: Lazy<Vec<(String, Span, Ty)>>,
}

#[derive(Clone, Copy)]
pub(crate) enum TypeSrc<'a> {
    Struct(&'a ast::StructItem),
    /// Public type of an invariant struct. Only the private representation has fields.
    Invariant { base: TypeId, predicate: &'a ast::StructInvariant },
    Enum(&'a ast::EnumItem),
    Alias(&'a ast::TypeAliasItem),
}

#[derive(Clone, Debug)]
pub(crate) struct FieldInfo {
    pub name: String,
    pub span: Span,
    pub ty: Ty,
    pub public: bool,
}

pub(crate) struct TypeRec<'a> {
    pub src: Src<'a>,
    pub name: String,
    pub kind: TypeSrc<'a>,
    /// The Core type id of a struct, an enum or a refinement alias; `None` for a transparent
    /// alias, which does not exist in Core.
    pub core: Option<TypeId>,
    /// Struct fields, or the target of a transparent alias, or the base of a refinement.
    pub resolved: Lazy<Resolved>,
    /// The refinement predicate (refinement aliases only).
    pub pred: Lazy<Spec>,
}

impl TypeRec<'_> {
    /// The hidden representation of an invariant has a Core declaration but no
    /// entry in the source namespace. Only the refinement has source visibility.
    pub fn hidden_fields(&self) -> bool {
        matches!(self.kind, TypeSrc::Struct(s) if s.invariant.is_some())
    }

    pub fn public(&self) -> bool {
        self.src.item.vis.is_pub() && !self.hidden_fields()
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Resolved {
    Fields(Vec<FieldInfo>),
    Variants(Vec<VariantInfo>),
    Alias(Ty),
    Base(Ty),
}

/// How a variant's payload is written (ch. 01 §8.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VariantShape {
    /// `V`: no payload.
    Unit,
    /// `V(A, B)`: positional fields `0`, `1`, ….
    Tuple,
    /// `V { x: A }`: named fields.
    Named,
}

/// One variant of an enum: its name and payload fields (empty for a unit variant).
#[derive(Clone, Debug)]
pub(crate) struct VariantInfo {
    pub name: String,
    pub shape: VariantShape,
    pub fields: Vec<FieldInfo>,
}

/// [0.2] A type the front end creates on demand: it has no source item. Its Core type id
/// follows every source-defined type (`Env::synth_id`), in order of first demand, which is
/// deterministic (ch. 03 §6.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SynthType {
    /// The prelude's nominal, fieldless allocation error.
    AllocError,
    /// A tuple type `(A, B, …)`: a struct with origin `Tuple` and fields `0`, `1`, ….
    Tuple(Vec<Ty>),
    /// `Result<T, E>` (`Ok(T)`, `Err(E)`): an enum with origin `Instance`. Built in until the
    /// `std` prelude (plan lane L12) and the monomorphiser (lane L3) provide it.
    Result(Ty, Ty),
}

/// The module of the built-in `Result` instances (the `std` prelude's module).
pub(crate) const PRELUDE_MODULE: &str = "prelude";

pub(crate) struct ConstRec<'a> {
    pub src: Src<'a>,
    pub name: String,
    pub c: &'a ast::ConstItem,
    pub ty: Lazy<Ty>,
    pub value: Lazy<CValue>,
}

pub(crate) struct ExampleRec<'a> {
    pub src: Src<'a>,
    /// `k` of `@example<k>`, counted per module.
    pub k: u32,
    pub ex: &'a ast::ExampleItem,
}

pub(crate) struct Env<'a> {
    pub loaded: &'a Loaded,
    pub diags: Diagnostics,
    /// While positive, diagnostics are dropped (probing resolution for type inference).
    pub quiet: u32,
    /// The first source use supplies a location for any generated spec
    /// declaration. Only the operation and type arguments identify a record.
    pub optional_intrinsics: Vec<(Intrinsic, Vec<Ty>, Span)>,
    pub ns: Vec<BTreeMap<String, NsEntry>>,
    /// Module names to ids.
    pub module_ids: BTreeMap<String, ModId>,
    /// Modules of the checked toolchain library, also addressable with a
    /// `std::` qualifier. Their canonical Core and interface names stay flat.
    std_modules: BTreeSet<String>,
    /// Already checked 0.1 dependencies in a 0.2 root. In particular, a
    /// recursive `capacity` in one of these modules is an ordinary spec call.
    legacy_modules: BTreeSet<String>,
    pub traits: crate::traits::Traits<'a>,
    pub mono: crate::mono::Mono,
    pub fns: Vec<FnRec<'a>>,
    pub spec_fns: Vec<SpecFnRec<'a>>,
    pub lemmas: Vec<LemmaRec<'a>>,
    pub types: Vec<TypeRec<'a>>,
    pub consts: Vec<ConstRec<'a>>,
    pub const_fns: Vec<(Src<'a>, &'a ast::FnItem)>,
    pub const_stack: Vec<usize>,
    pub examples: Vec<ExampleRec<'a>>,
    /// Core type id to index in `types`.
    pub core_types: Vec<usize>,
    /// Module dependency edges (`from`, `to`) with the first reference's span.
    pub mod_edges: BTreeMap<(ModId, ModId), Span>,
    /// Per module: the other modules whose spec items its spec file uses.
    pub spec_deps: Vec<BTreeSet<ModId>>,
    /// Every reference [`Env::check_access`] allowed, by occurrence, with the context it was
    /// written in. Observation only: nothing the checker decides reads it (see [`crate::refs`]).
    pub observed: BTreeMap<(Span, Def), Ctx>,
    /// The language profile of the package.
    pub profile: crate::LanguageProfile,
    /// [0.2] Types created on demand, in order of first demand (see [`SynthType`]).
    pub synth: Vec<SynthType>,
    /// [0.2] Inherent methods per Core type id of a source-defined struct or enum: method name
    /// to index in `fns` (ch. 01 §8.5).
    pub methods: BTreeMap<(TypeId, String), usize>,
    /// The inherent specification view of a nominal type (ch. 02 §11.1).
    pub views: BTreeMap<TypeId, usize>,
    /// Generated lock function -> the enclosing with_lock call. Callback
    /// functions follow their owners in the worklist.
    pub lock_callbacks: BTreeMap<usize, Span>,
    /// [0.2] Inherent `impl` blocks, in collection order.
    pub impls: Vec<ImplRec<'a>>,
    /// [0.2] Per function record: the inherent `impl` block it is a method of.
    pub method_of: BTreeMap<usize, usize>,
    /// [0.2] The bytes of each distinct string literal lent as a constant (`Arg::Const`), in
    /// order of first use. Literal `k` is package constant `consts.len() + k`.
    pub lit_consts: Vec<Vec<u8>>,
}

/// The first FnId of a package-defined function (the five output intrinsics come first).
pub(crate) const FIRST_USER_FN: u32 = 5;

impl<'a> Env<'a> {
    pub fn err(&mut self, code: &str, span: Span, msg: impl Into<String>) {
        self.push_diag(Diagnostic::error(code, span, msg));
    }

    pub fn push_diag(&mut self, d: Diagnostic) {
        if self.quiet == 0 {
            self.diags.push(d);
        }
    }

    pub fn module_name(&self, m: ModId) -> &str {
        &self.loaded.modules[m].name
    }

    /// Whether the package is checked against the 0.2 services profile.
    pub fn v02(&self) -> bool {
        self.profile == crate::LanguageProfile::V0_2
    }

    pub fn services_operations(&self, m: ModId) -> bool {
        self.v02() && !self.legacy_modules.contains(self.module_name(m))
    }

    /// The Core type id of a synthetic type, created on first demand.
    pub fn synth_id(&mut self, t: SynthType) -> TypeId {
        let k = match self.synth.iter().position(|x| *x == t) {
            Some(k) => k,
            None => {
                self.synth.push(t);
                self.synth.len() - 1
            }
        };
        TypeId((self.core_types.len() + k) as u32)
    }

    /// [0.2] The package constant number of a string literal's bytes (one per distinct
    /// literal).
    pub fn literal_const(&mut self, bytes: Vec<u8>) -> u32 {
        let k = match self.lit_consts.iter().position(|b| *b == bytes) {
            Some(k) => k,
            None => {
                self.lit_consts.push(bytes);
                self.lit_consts.len() - 1
            }
        };
        (self.consts.len() + k) as u32
    }

    /// The synthetic type behind a Core type id, if it is one.
    pub fn synth_of(&self, id: TypeId) -> Option<&SynthType> {
        id.index().checked_sub(self.core_types.len()).and_then(|k| self.synth.get(k))
    }

    pub fn optional_id(&mut self, i: Intrinsic, span: Span) -> FnId {
        self.instance_id(i, Vec::new(), span)
    }

    pub fn instance_id(&mut self, i: Intrinsic, args: Vec<Ty>, span: Span) -> FnId {
        let pos = self.optional_intrinsics.iter().position(|(op, ts, _)| *op == i && *ts == args).unwrap_or_else(|| {
            self.optional_intrinsics.push((i, args, span));
            self.optional_intrinsics.len() - 1
        });
        // Generic instances discovered later must not collide with optional records.
        if self.mono.enabled { FnId(u32::MAX - pos as u32) } else { Self::fn_id(self.fns.len() + pos) }
    }

    pub fn fn_id(idx: usize) -> FnId {
        FnId(FIRST_USER_FN + idx as u32)
    }

    // -----------------------------------------------------------------------------------------
    // Collection

    #[cfg(test)]
    pub fn new(loaded: &'a Loaded, profile: crate::LanguageProfile) -> Env<'a> {
        Self::with_origins(loaded, profile, &BTreeSet::new(), &BTreeSet::new())
    }

    pub fn with_origins(
        loaded: &'a Loaded,
        profile: crate::LanguageProfile,
        std_modules: &BTreeSet<String>,
        legacy_modules: &BTreeSet<String>,
    ) -> Env<'a> {
        let n = loaded.modules.len();
        let mut env = Env {
            loaded,
            diags: Diagnostics::new(),
            quiet: 0,
            optional_intrinsics: Vec::new(),
            ns: vec![BTreeMap::new(); n],
            module_ids: loaded.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect(),
            std_modules: std_modules.clone(),
            legacy_modules: legacy_modules.clone(),
            traits: Default::default(),
            mono: crate::mono::Mono::default(),
            fns: Vec::new(),
            spec_fns: Vec::new(),
            lemmas: Vec::new(),
            types: Vec::new(),
            consts: Vec::new(),
            const_fns: Vec::new(),
            const_stack: Vec::new(),
            examples: Vec::new(),
            core_types: Vec::new(),
            mod_edges: BTreeMap::new(),
            spec_deps: vec![BTreeSet::new(); n],
            observed: BTreeMap::new(),
            profile,
            synth: Vec::new(),
            methods: BTreeMap::new(),
            views: BTreeMap::new(),
            lock_callbacks: BTreeMap::new(),
            impls: Vec::new(),
            method_of: BTreeMap::new(),
            lit_consts: Vec::new(),
        };
        for m in 0..n {
            env.collect_module(m);
        }
        for m in 0..n {
            env.collect_uses(m);
        }
        env.collect_record_instances();
        env.collect_methods();
        env.check_supertraits();
        env.collect_generics();
        env
    }

    fn files_of(&self, m: ModId) -> Vec<(FileRole, FileId, &'a ast::File)> {
        let loaded: &'a Loaded = self.loaded;
        let mut out = Vec::new();
        for role in ROLE_ORDER {
            if let Some(f) = loaded.modules[m].files[role_slot(role)] {
                if let Some(tree) = &loaded.asts[f.0 as usize] {
                    out.push((role, f, tree));
                }
            }
        }
        out
    }

    fn define(&mut self, m: ModId, name: &ast::Ident, def: Def) {
        if name.name == "scratch_bytes" {
            self.err(codes::DUPLICATE_DEFINITION, name.span, "the built-in scratch_bytes operation cannot be redefined");
            return;
        }
        let services = self.services_operations(m);
        if reserved_operation(&name.name, services) {
            let kind = if services { "operation" } else { "console operation" };
            self.err(
                codes::DUPLICATE_DEFINITION,
                name.span,
                format!("`{}` is the name of a built-in {kind} and cannot be redefined", name.name),
            );
            return;
        }
        if let Some(prev) = self.ns[m].get(&name.name) {
            let prev = prev.span;
            self.push_diag(
                Diagnostic::error(codes::DUPLICATE_DEFINITION, name.span, format!("`{}` is defined twice in module `{}`", name.name, self.module_name(m)))
                    .with_label(prev, "first defined here"),
            );
            return;
        }
        self.ns[m].insert(name.name.clone(), NsEntry { def, span: name.span, imported: false });
    }

    fn collect_module(&mut self, m: ModId) {
        let mut example_k = 0u32;
        // Share the written receiver and method names across this module's
        // spec and implementation files. Trait methods belong to a separate namespace.
        let mut inherent = BTreeMap::new();
        for (role, _file, tree) in self.files_of(m) {
            for item in &tree.items {
                let src = Src { module: m, role, item, imp: None, instance: None };
                match &item.kind {
                    ItemKind::Fn(f) if f.constant.is_some() => {
                        let idx = self.const_fns.len();
                        self.const_fns.push((src, f));
                        self.define(m, &f.name, Def::ConstFn(idx));
                    }
                    ItemKind::Fn(f) => {
                        let is_decl = f.body.is_none();
                        // An implementation attaches to the contract declaration of the same name.
                        if !is_decl && role == FileRole::Impl {
                            if let Some(NsEntry { def: Def::Fn(idx), .. }) = self.ns[m].get(&f.name.name).cloned() {
                                if self.fns[idx].decl.is_some() && self.fns[idx].imp.is_none() {
                                    self.fns[idx].imp = Some((src, f));
                                    continue;
                                }
                            }
                        }
                        let idx = self.fns.len();
                        self.fns.push(FnRec {
                            module: m,
                            name: f.name.name.clone(),
                            decl: if is_decl { Some((src, f)) } else { None },
                            imp: if is_decl { None } else { Some((src, f)) },
                            sig: Lazy::Todo,
                        });
                        self.define(m, &f.name, Def::Fn(idx));
                    }
                    ItemKind::SpecFn(f) => {
                        let idx = self.spec_fns.len();
                        self.spec_fns.push(SpecFnRec { src, name: f.name.name.clone(), f, sig: Lazy::Todo });
                        self.define(m, &f.name, Def::SpecFn(idx));
                    }
                    ItemKind::Lemma(l) => {
                        let idx = self.lemmas.len();
                        self.lemmas.push(LemmaRec { src, name: l.name.name.clone(), kind: LemmaSrc::Lemma(l), sig: Lazy::Todo });
                        self.define(m, &l.name, Def::Lemma(idx));
                    }
                    ItemKind::Axiom(a) => {
                        let idx = self.lemmas.len();
                        self.lemmas.push(LemmaRec { src, name: a.name.name.clone(), kind: LemmaSrc::Axiom(a), sig: Lazy::Todo });
                        self.define(m, &a.name, Def::Lemma(idx));
                    }
                    ItemKind::Struct(s) => {
                        if let Some(predicate) = &s.invariant {
                            // Only the refinement is in the source namespace. Its base has
                            // an unspellable name and is built only inside a constructor.
                            let base = TypeId(self.core_types.len() as u32);
                            self.core_types.push(self.types.len());
                            self.types.push(TypeRec {
                                src,
                                name: format!("{{fields#{}}}", s.name.name),
                                kind: TypeSrc::Struct(s),
                                core: Some(base),
                                resolved: Lazy::Todo,
                                pred: Lazy::Todo,
                            });
                            self.add_type(src, &s.name, TypeSrc::Invariant { base, predicate }, true);
                        } else {
                            self.add_type(src, &s.name, TypeSrc::Struct(s), true);
                        }
                    }
                    ItemKind::Enum(e) => self.add_type(src, &e.name, TypeSrc::Enum(e), true),
                    ItemKind::TypeAlias(a) => self.add_type(src, &a.name, TypeSrc::Alias(a), a.refinement.is_some()),
                    ItemKind::Const(c) => {
                        let idx = self.consts.len();
                        self.consts.push(ConstRec { src, name: c.name.name.clone(), c, ty: Lazy::Todo, value: Lazy::Todo });
                        self.define(m, &c.name, Def::Const(idx));
                    }
                    ItemKind::Example(ex) => {
                        example_k += 1;
                        self.examples.push(ExampleRec { src, k: example_k, ex });
                    }
                    ItemKind::Use(_) | ItemKind::Mod(_) => {}
                    ItemKind::Trait(t) if self.v02() => {
                        let index = self.traits.decls.len();
                        self.traits.decls.push((src, t));
                        self.define(m, &t.name, Def::Trait(index));
                    }
                    ItemKind::Impl(i) if self.v02() && i.generics.is_none() => self.collect_impl(m, role, i, &mut inherent),
                    ItemKind::Trait(_) | ItemKind::Impl(_) => {
                        use makoto_syntax::codes::Unsupported as U;
                        let u = if matches!(item.kind, ItemKind::Trait(_)) { U::Traits } else { U::Methods };
                        let (code, msg) = crate::beyond_0_1(u);
                        self.err(code, item.span, msg);
                    }
                }
            }
        }
    }

    /// [0.2] An inherent `impl` block: each method becomes a function record (not a module
    /// item: methods are found through their type). A method declared in the spec file and
    /// implemented in the implementation file is paired by `Self` type name and method name.
    fn collect_impl(&mut self, m: ModId, role: FileRole, i: &'a ast::ImplItem, inherent: &mut BTreeMap<String, BTreeMap<&'a str, usize>>) {
        let k = self.impls.len();
        self.impls.push(ImplRec { module: m, role, imp: i, self_ty: Lazy::Todo });
        let mut methods = i.trait_ref.is_none().then(|| inherent.entry(impl_key(i)).or_default());
        for member in &i.items {
            let src = Src { module: m, role, item: member, imp: Some(k), instance: None };
            let ItemKind::Fn(f) = &member.kind else {
                if i.trait_ref.is_some() {
                    // Spec functions and laws are paired after resolving the trait.
                    continue;
                }
                // Views are indexed after resolving the nominal receiver type.
                if let ItemKind::SpecFn(f) = &member.kind {
                    if f.name.name == "view" {
                        continue;
                    }
                }
                let what = member.kind.keyword();
                self.err(codes::WRONG_KIND, member.span, format!("not yet supported by this 0.2 front end: `{what}` items in an inherent `impl` block"));
                continue;
            };
            let is_decl = f.body.is_none();
            let idx = self.fns.len();
            if let Some(methods) = methods.as_deref_mut() {
                if let Some(&fi) = methods.get(f.name.name.as_str()) {
                    let rec = &mut self.fns[fi];
                    if !is_decl && role == FileRole::Impl && rec.decl.is_some() && rec.imp.is_none() {
                        rec.imp = Some((src, f));
                    } else {
                        let prev = rec.head().1.name.span;
                        self.push_diag(
                            Diagnostic::error(codes::DUPLICATE_DEFINITION, f.name.span, format!("method `{}` is defined twice for `{}`", f.name.name, impl_key(i)))
                                .with_label(prev, "first defined here"),
                        );
                    }
                    continue;
                }
                methods.insert(&f.name.name, idx);
            }
            self.fns.push(FnRec {
                module: m,
                name: f.name.name.clone(),
                decl: if is_decl { Some((src, f)) } else { None },
                imp: if is_decl { None } else { Some((src, f)) },
                sig: Lazy::Todo,
            });
            self.method_of.insert(idx, k);
        }
    }

    /// [0.2] Resolve each inherent `impl` block's `Self` type and index its methods.
    fn collect_methods(&mut self) {
        self.check_trait_declarations();
        // Preserve function-table order within each block. Trait defaults
        // are added while processing their own block, after its explicit methods.
        let mut explicit = vec![Vec::new(); self.impls.len()];
        for (&fi, &k) in &self.method_of {
            explicit[k].push(fi);
        }
        for (k, fns) in explicit.into_iter().enumerate() {
            if self.impls[k].imp.trait_ref.is_some() {
                let id = if let ast::TypeKind::Int(i) = self.impls[k].imp.self_ty.kind {
                    let ty = crate::types::int_ty(i);
                    self.impls[k].self_ty = Lazy::Done(Ty::Int(ty));
                    crate::traits::Receiver::Int(ty)
                } else {
                    let Some(id) = self.impl_type_id(k) else { continue };
                    crate::traits::Receiver::Nominal(id)
                };
                self.collect_trait_impl(k, id, &fns);
                continue;
            }
            let Some(id) = self.impl_type_id(k) else { continue };
            for item in &self.impls[k].imp.items {
                let ItemKind::SpecFn(f) = &item.kind else { continue };
                if f.name.name != "view" { continue; }
                if f.generics.is_some() || !f.params.is_empty() || !matches!(&f.self_param, Some(p) if p.kind == ast::SelfKind::Ref) {
                    self.err(codes::BAD_ARGUMENTS, item.span, "a view must have the signature `spec fn view(&self) -> V`");
                    continue;
                }
                if self.views.contains_key(&id) || self.methods.contains_key(&(id, f.name.name.clone())) {
                    self.err(codes::DUPLICATE_DEFINITION, f.name.span, "duplicate method `view` for this type");
                    continue;
                }
                let block = &self.impls[k];
                let src = Src { module: block.module, role: block.role, item, imp: Some(k), instance: None };
                let name = f.name.name.clone();
                self.views.insert(id, self.spec_fns.len());
                self.spec_fns.push(SpecFnRec { src, name, f, sig: Lazy::Todo });
            }
            for fi in fns {
                let name = self.fns[fi].name.clone();
                if name == "view" && self.views.contains_key(&id) {
                    self.err(codes::DUPLICATE_DEFINITION, self.fns[fi].head().1.name.span, "duplicate method `view` for this type");
                    continue;
                }
                match self.methods.get(&(id, name.clone())) {
                    Some(&prev) if prev != fi => {
                        let span = self.fns[fi].head().1.name.span;
                        let first = self.fns[prev].head().1.name.span;
                        self.push_diag(
                            Diagnostic::error(codes::DUPLICATE_DEFINITION, span, format!("method `{name}` is defined twice for this type"))
                                .with_label(first, "first defined here"),
                        );
                    }
                    _ => {
                        self.methods.insert((id, name), fi);
                    }
                }
            }
        }
    }

    /// The `Self` type of an inherent `impl` block: a struct or enum defined in this package.
    fn impl_type_id(&mut self, k: usize) -> Option<TypeId> {
        match &self.impls[k].self_ty {
            Lazy::Done(Ty::Struct(id) | Ty::Enum(id)) => return Some(*id),
            Lazy::Done(Ty::Refined(id)) => return self.invariant_base(*id),
            Lazy::Done(_) | Lazy::Failed | Lazy::Busy => return None,
            Lazy::Todo => {}
        }
        self.impls[k].self_ty = Lazy::Busy;
        let (m, role, imp) = (self.impls[k].module, self.impls[k].role, self.impls[k].imp);
        let cx = Ctx { module: m, role, imp: None, instance: None, record: None };
        let r = match &imp.self_ty.kind {
            ast::TypeKind::Instance { path, args } => self.record_instance(cx, path, args).ok(),
            ast::TypeKind::Path(p) => match self.resolve_item(cx, p) {
                Ok(Def::Type(idx)) => match (self.types[idx].kind, self.types[idx].core) {
                    (TypeSrc::Struct(s), Some(id)) if s.generics.is_none() => Some(Ty::Struct(id)),
                    (TypeSrc::Invariant { .. }, Some(id)) => Some(Ty::Refined(id)),
                    (TypeSrc::Enum(_), Some(id)) => Some(Ty::Enum(id)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        match r {
            Some(t @ Ty::Refined(id)) => {
                self.impls[k].self_ty = Lazy::Done(t);
                self.invariant_base(id)
            }
            Some(t @ (Ty::Struct(id) | Ty::Enum(id))) => {
                self.impls[k].self_ty = Lazy::Done(t);
                Some(id)
            }
            _ => {
                self.err(
                    codes::ORPHAN_IMPL,
                    imp.self_ty.span,
                    "an inherent `impl` block is for a struct or enum defined in this package (ch. 01 §8.5)",
                );
                self.impls[k].self_ty = Lazy::Failed;
                None
            }
        }
    }

    /// [0.2] The `Self` type at `cx`, if `cx` is inside an inherent `impl` block.
    pub fn impl_self_ty(&mut self, cx: Ctx) -> Option<Ty> {
        let k = cx.imp?;
        if self.impls[k].self_ty.done().is_none() {
            self.impl_type_id(k)?;
        }
        self.impls[k].self_ty.done().cloned()
    }

    fn add_type(&mut self, src: Src<'a>, name: &'a ast::Ident, kind: TypeSrc<'a>, in_core: bool) {
        let idx = self.types.len();
        let core = if in_core {
            let id = TypeId(self.core_types.len() as u32);
            self.core_types.push(idx);
            Some(id)
        } else {
            None
        };
        self.types.push(TypeRec { src, name: name.name.clone(), kind, core, resolved: Lazy::Todo, pred: Lazy::Todo });
        self.define(src.module, name, Def::Type(idx));
    }

    /// Whether a definition is "defined in a spec file" (ch. 02 §10.1 rule 2).
    pub fn spec_defined(&self, def: Def) -> bool {
        match def {
            Def::Trait(i) => self.traits.decls[i].0.role == FileRole::Spec,
            Def::Fn(i) => self.fns[i].decl.is_some()
                || self.traits.methods.get(&i).is_some_and(|member| self.spec_defined(Def::Trait(member.trait_id))),
            Def::SpecFn(i) => self.spec_fns[i].src.role == FileRole::Spec,
            Def::Lemma(_) => false,
            Def::Type(i) => self.types[i].src.role == FileRole::Spec,
            Def::Const(i) => self.consts[i].src.role == FileRole::Spec,
            Def::ConstFn(i) => self.const_fns[i].0.role == FileRole::Spec,
        }
    }

    pub fn def_module(&self, def: Def) -> ModId {
        match def {
            Def::Trait(i) => self.traits.decls[i].0.module,
            Def::Fn(i) => self.fns[i].module,
            Def::SpecFn(i) => self.spec_fns[i].src.module,
            Def::Lemma(i) => self.lemmas[i].src.module,
            Def::Type(i) => self.types[i].src.module,
            Def::Const(i) => self.consts[i].src.module,
            Def::ConstFn(i) => self.const_fns[i].0.module,
        }
    }

    pub fn def_public(&self, def: Def) -> bool {
        match def {
            Def::Trait(i) => self.traits.decls[i].0.item.vis.is_pub(),
            Def::Fn(i) => self.traits.methods.get(&i).map_or_else(
                || self.fns[i].head().0.item.vis.is_pub(), |m| self.def_public(Def::Trait(m.trait_id)),
            ),
            Def::SpecFn(i) => self.traits.specs.get(&i).map_or_else(
                || self.spec_fns[i].src.item.vis.is_pub(), |m| self.def_public(Def::Trait(m.trait_id)),
            ),
            Def::Lemma(i) => self.traits.laws.get(&i).map_or_else(
                || self.lemmas[i].src.item.vis.is_pub(), |m| self.def_public(Def::Trait(m.trait_id)),
            ),
            Def::Type(i) => self.types[i].public(),
            Def::Const(i) => self.consts[i].src.item.vis.is_pub(),
            Def::ConstFn(i) => self.const_fns[i].0.item.vis.is_pub(),
        }
    }

    pub fn def_name(&self, def: Def) -> String {
        let (m, n) = match def {
            Def::Trait(i) => (self.traits.decls[i].0.module, &self.traits.decls[i].1.name.name),
            Def::Fn(i) => (self.fns[i].module, &self.fns[i].name),
            Def::SpecFn(i) => (self.spec_fns[i].src.module, &self.spec_fns[i].name),
            Def::Lemma(i) => (self.lemmas[i].src.module, &self.lemmas[i].name),
            Def::Type(i) => (self.types[i].src.module, &self.types[i].name),
            Def::Const(i) => (self.consts[i].src.module, &self.consts[i].name),
            Def::ConstFn(i) => (self.const_fns[i].0.module, &self.const_fns[i].1.name.name),
        };
        format!("{}::{}", self.module_name(m), n)
    }

    fn collect_uses(&mut self, m: ModId) {
        let mut imported_modules = BTreeMap::new();
        let mut companion_imports = BTreeSet::new();
        for (role, _file, tree) in self.files_of(m) {
            let uses = tree.items.iter().filter_map(|item| match &item.kind {
                ItemKind::Use(u) => Some((u, item.span)),
                _ => None,
            });
            // Each name in a group is a distinct reference. Keep the historical
            // whole-item span for an ungrouped import.
            let bindings = uses.flat_map(|(u, item_span)| {
                u.names().iter().map(move |name| {
                    let span = if matches!(u.names, ast::UseNames::One(_)) { item_span } else { name.span };
                    (&u.module, name, span)
                })
            });
            for (module, import, span) in bindings {
                // The dedicated Spawn operation is available in the 0.2 task
                // namespace even before the optional task library is linked.
                // An ordinary user module must never impersonate this import.
                if self.v02() && module.name == "std" && import.name == "task" && !self.std_modules.contains("task") {
                    if self.is_module("task") || self.module_ids.get("std").is_some_and(|&id| self.ns[id].contains_key("task")) {
                        self.err(codes::AMBIGUOUS_PATH, span, "the built-in task namespace conflicts with a user module or item");
                    } else if self.ns[m].contains_key("task") || imported_modules.insert("task".into(), import.span).is_some() {
                        self.err(codes::DUPLICATE_DEFINITION, span, "task is already defined or imported");
                    }
                    continue;
                }
                // A carried module is already in the flat module table. An
                // explicit `use std::task;` records that same dependency and
                // reserves the imported name across companion files.
                if self.v02() && module.name == "std" && self.std_modules.contains(&import.name) {
                    let name = &import.name;
                    let Some(&target) = self.module_ids.get(name) else {
                        self.err(codes::BAD_IMPORT, import.span, format!("the toolchain did not link `std::{name}`"));
                        continue;
                    };
                    if self.module_ids.get("std").is_some_and(|&id| self.ns[id].contains_key(name)) {
                        self.err(codes::AMBIGUOUS_PATH, span, format!("`std::{name}` names both an item and a toolchain module"));
                    } else if self.ns[m].contains_key(name) || !companion_imports.insert((name.clone(), role_slot(role))) {
                        self.err(codes::DUPLICATE_DEFINITION, import.span, format!("`{name}` is already defined or imported"));
                    } else if role == FileRole::Spec && self.loaded.modules[target].files[role_slot(role)].is_none() {
                        self.err(codes::SPEC_FILE_REFERENCE, span, format!("`std::{name}` has no specification file"));
                    } else if m != target {
                        imported_modules.insert(name.clone(), import.span);
                        self.mod_edges.entry((m, target)).or_insert(span);
                        if role == FileRole::Spec {
                            self.spec_deps[m].insert(target);
                        }
                    }
                    continue;
                }
                let Some(target_mod) = self.module_id(&module.name) else {
                    self.err(codes::BAD_IMPORT, module.span, format!("`{}` is not a module of this package", module.name));
                    continue;
                };
                let Some(entry) = self.ns[target_mod].get(&import.name).filter(|e| !e.imported).cloned() else {
                    self.err(
                        codes::BAD_IMPORT,
                        import.span,
                        format!("module `{}` has no item `{}` (there are no re-exports in 0.1)", module.name, import.name),
                    );
                    continue;
                };
                let cx = Ctx { module: m, role, imp: None, instance: None, record: None };
                if !self.check_access(cx, entry.def, span) {
                    continue;
                }
                if self.services_operations(m) && reserved_operation(&import.name, true) {
                    self.err(
                        codes::DUPLICATE_DEFINITION,
                        import.span,
                        format!(
                            "refer to `{}::{}` by its qualified name because `{}` is a built-in operation in 0.2",
                            module.name, import.name, import.name,
                        ),
                    );
                    continue;
                }
                if let Some(prev) = self.ns[m].get(&import.name).map(|entry| entry.span).or_else(|| imported_modules.get(&import.name).copied()) {
                    self.push_diag(
                        Diagnostic::error(
                            codes::DUPLICATE_DEFINITION,
                            import.span,
                            format!("`{}` is imported, but the name is already defined or imported in module `{}`", import.name, self.module_name(m)),
                        )
                        .with_label(prev, "first defined here"),
                    );
                    continue;
                }
                self.ns[m].insert(import.name.clone(), NsEntry { def: entry.def, span: import.span, imported: true });
            }
        }
    }

    /// Visibility, the sealed-interface rule and dependency recording for a reference from
    /// `cx` to `def`. Reports and returns `false` when the reference is not allowed.
    pub fn check_access(&mut self, cx: Ctx, def: Def, span: Span) -> bool {
        let target = self.def_module(def);
        if target != cx.module && !self.def_public(def) {
            self.err(codes::PRIVATE_ITEM, span, format!("`{}` is private to module `{}`", self.def_name(def), self.module_name(target)));
            return false;
        }
        if cx.role == FileRole::Spec && !self.spec_defined(def) {
            self.err(
                codes::SPEC_FILE_REFERENCE,
                span,
                format!(
                    "a spec file may refer only to items defined in spec files, and `{}` is not (ch. 02 §10.1)",
                    self.def_name(def)
                ),
            );
            return false;
        }
        if target != cx.module {
            self.mod_edges.entry((cx.module, target)).or_insert(span);
            if cx.role == FileRole::Spec {
                self.spec_deps[cx.module].insert(target);
            }
        }
        self.observed.entry((span, def)).or_insert(cx);
        true
    }

    // -----------------------------------------------------------------------------------------
    // Resolution

    /// Look up a one-segment name among the module's items and imports. Reports nothing.
    pub fn lookup_local_ns(&self, m: ModId, name: &str) -> Option<Def> {
        self.ns[m].get(name).map(|e| e.def).or_else(|| {
            let module = match name {
                "Ordering" | "Eq" | "Ord" | "Clone" => "cmp",
                "String" => "string",
                _ => return None,
            };
            if !self.std_modules.contains(module) {
                return None;
            }
            let &id = self.module_ids.get(module)?;
            self.ns[id].get(name).filter(|e| !e.imported).map(|e| e.def)
        })
    }

    pub fn std_cmp(&self, m: ModId) -> bool {
        self.v02() && self.std_modules.contains("cmp") && self.module_name(m) == "cmp"
    }

    /// Resolve an item path `x` or `m::x` (not an enum variant). Reports errors.
    pub fn resolve_item(&mut self, cx: Ctx, path: &ast::Path) -> Result<Def, ()> {
        match &path.prefix {
            None => match self.lookup_local_ns(cx.module, &path.name.name) {
                Some(def) => {
                    if self.check_access(cx, def, path.span) {
                        Ok(def)
                    } else {
                        Err(())
                    }
                }
                None => {
                    self.err(codes::UNKNOWN_NAME, path.span, format!("cannot find `{}` in this scope", path.name.name));
                    Err(())
                }
            },
            Some(prefix) => {
                let Some(m) = self.module_id(&prefix.name) else {
                    self.err(codes::UNKNOWN_NAME, prefix.span, format!("`{}` is not a module of this package", prefix.name));
                    return Err(());
                };
                match self.ns[m].get(&path.name.name).filter(|e| !e.imported).map(|e| e.def) {
                    Some(def) => {
                        if self.check_access(cx, def, path.span) {
                            Ok(def)
                        } else {
                            Err(())
                        }
                    }
                    None => {
                        self.err(
                            codes::UNKNOWN_NAME,
                            path.name.span,
                            format!("module `{}` has no item `{}`", prefix.name, path.name.name),
                        );
                        Err(())
                    }
                }
            }
        }
    }

    fn module_id(&self, name: &str) -> Option<ModId> {
        let module = match name.strip_prefix("std::") {
            Some(m) if self.v02() && self.std_modules.contains(m) => m,
            Some(_) => return None,
            None => name,
        };
        self.module_ids.get(module).copied()
    }

    /// Whether `name` is a module of the package.
    pub fn is_module(&self, name: &str) -> bool {
        self.module_id(name).is_some()
    }
}

/// [0.2] The pairing key of an inherent `impl` block: the written `Self` type.
fn impl_key(i: &ast::ImplItem) -> String {
    match &i.self_ty.kind {
        // All uses of a generic record must agree on its sole checked
        // specialization, including the declaration and body of each impl.
        ast::TypeKind::Path(p) | ast::TypeKind::Instance { path: p, .. } => match &p.prefix {
            Some(m) => format!("{}::{}", m.name, p.name.name),
            None => p.name.name.clone(),
        },
        _ => format!("{:?}", i.self_ty.kind),
    }
}
