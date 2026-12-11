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

pub(crate) fn intrinsic_by_name(name: &str) -> Option<Intrinsic> {
    INTRINSIC_NAMES.iter().find(|(n, _)| *n == name).map(|(_, i)| *i).or_else(|| makoto_core::HostOp::named(name).map(Intrinsic::Host))
}

/// Where a name is being resolved: the module and the role of the file the reference is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Ctx {
    pub module: ModId,
    pub role: FileRole,
}

/// A definition in a module namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Def {
    Fn(usize),
    SpecFn(usize),
    Lemma(usize),
    Type(usize),
    Const(usize),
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
}

impl Src<'_> {
    pub fn ctx(&self) -> Ctx {
        Ctx { module: self.module, role: self.role }
    }
}

pub(crate) struct FnRec<'a> {
    pub module: ModId,
    pub name: String,
    pub decl: Option<(Src<'a>, &'a ast::FnItem)>,
    pub imp: Option<(Src<'a>, &'a ast::FnItem)>,
    pub sig: Lazy<FnSig>,
}

impl<'a> FnRec<'a> {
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

#[derive(Clone, Debug)]
pub(crate) enum Resolved {
    Fields(Vec<FieldInfo>),
    Variants(Vec<String>),
    Alias(Ty),
    Base(Ty),
}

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
    pub optional_intrinsics: Vec<Intrinsic>,
    pub ns: Vec<BTreeMap<String, NsEntry>>,
    /// Module names to ids.
    pub module_ids: BTreeMap<String, ModId>,
    pub fns: Vec<FnRec<'a>>,
    pub spec_fns: Vec<SpecFnRec<'a>>,
    pub lemmas: Vec<LemmaRec<'a>>,
    pub types: Vec<TypeRec<'a>>,
    pub consts: Vec<ConstRec<'a>>,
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

    pub fn optional_id(&mut self, i: Intrinsic) -> FnId {
        let pos = self.optional_intrinsics.iter().position(|v| *v == i).unwrap_or_else(|| {
            self.optional_intrinsics.push(i);
            self.optional_intrinsics.len() - 1
        });
        Self::fn_id(self.fns.len() + pos)
    }

    pub fn fn_id(idx: usize) -> FnId {
        FnId(FIRST_USER_FN + idx as u32)
    }

    // -----------------------------------------------------------------------------------------
    // Collection

    pub fn new(loaded: &'a Loaded) -> Env<'a> {
        let n = loaded.modules.len();
        let mut env = Env {
            loaded,
            diags: Diagnostics::new(),
            quiet: 0,
            optional_intrinsics: Vec::new(),
            ns: vec![BTreeMap::new(); n],
            module_ids: loaded.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect(),
            fns: Vec::new(),
            spec_fns: Vec::new(),
            lemmas: Vec::new(),
            types: Vec::new(),
            consts: Vec::new(),
            examples: Vec::new(),
            core_types: Vec::new(),
            mod_edges: BTreeMap::new(),
            spec_deps: vec![BTreeSet::new(); n],
            observed: BTreeMap::new(),
        };
        for m in 0..n {
            env.collect_module(m);
        }
        for m in 0..n {
            env.collect_uses(m);
        }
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
        if intrinsic_by_name(&name.name).is_some() {
            self.err(
                codes::DUPLICATE_DEFINITION,
                name.span,
                format!("`{}` is the name of a built-in console operation and cannot be redefined", name.name),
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
        for (role, _file, tree) in self.files_of(m) {
            for item in &tree.items {
                let src = Src { module: m, role, item };
                match &item.kind {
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
                    ItemKind::Struct(s) => self.add_type(src, &s.name, TypeSrc::Struct(s), true),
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
            Def::Fn(i) => self.fns[i].decl.is_some(),
            Def::SpecFn(i) => self.spec_fns[i].src.role == FileRole::Spec,
            Def::Lemma(_) => false,
            Def::Type(i) => self.types[i].src.role == FileRole::Spec,
            Def::Const(i) => self.consts[i].src.role == FileRole::Spec,
        }
    }

    pub fn def_module(&self, def: Def) -> ModId {
        match def {
            Def::Fn(i) => self.fns[i].module,
            Def::SpecFn(i) => self.spec_fns[i].src.module,
            Def::Lemma(i) => self.lemmas[i].src.module,
            Def::Type(i) => self.types[i].src.module,
            Def::Const(i) => self.consts[i].src.module,
        }
    }

    pub fn def_public(&self, def: Def) -> bool {
        match def {
            Def::Fn(i) => self.fns[i].head().0.item.vis.is_pub(),
            Def::SpecFn(i) => self.spec_fns[i].src.item.vis.is_pub(),
            Def::Lemma(i) => self.lemmas[i].src.item.vis.is_pub(),
            Def::Type(i) => self.types[i].src.item.vis.is_pub(),
            Def::Const(i) => self.consts[i].src.item.vis.is_pub(),
        }
    }

    pub fn def_name(&self, def: Def) -> String {
        let (m, n) = match def {
            Def::Fn(i) => (self.fns[i].module, &self.fns[i].name),
            Def::SpecFn(i) => (self.spec_fns[i].src.module, &self.spec_fns[i].name),
            Def::Lemma(i) => (self.lemmas[i].src.module, &self.lemmas[i].name),
            Def::Type(i) => (self.types[i].src.module, &self.types[i].name),
            Def::Const(i) => (self.consts[i].src.module, &self.consts[i].name),
        };
        format!("{}::{}", self.module_name(m), n)
    }

    fn collect_uses(&mut self, m: ModId) {
        for (role, _file, tree) in self.files_of(m) {
            for item in &tree.items {
                let ItemKind::Use(u) = &item.kind else { continue };
                let Some(&target_mod) = self.module_ids.get(&u.module.name) else {
                    self.err(codes::BAD_IMPORT, u.module.span, format!("`{}` is not a module of this package", u.module.name));
                    continue;
                };
                let Some(entry) = self.ns[target_mod].get(&u.name.name).filter(|e| !e.imported).cloned() else {
                    self.err(
                        codes::BAD_IMPORT,
                        u.name.span,
                        format!("module `{}` has no item `{}` (there are no re-exports in 0.1)", u.module.name, u.name.name),
                    );
                    continue;
                };
                let cx = Ctx { module: m, role };
                if !self.check_access(cx, entry.def, item.span) {
                    continue;
                }
                if let Some(prev) = self.ns[m].get(&u.name.name) {
                    let prev = prev.span;
                    self.push_diag(
                        Diagnostic::error(
                            codes::DUPLICATE_DEFINITION,
                            u.name.span,
                            format!("`{}` is imported, but the name is already defined or imported in module `{}`", u.name.name, self.module_name(m)),
                        )
                        .with_label(prev, "first defined here"),
                    );
                    continue;
                }
                self.ns[m].insert(u.name.name.clone(), NsEntry { def: entry.def, span: u.name.span, imported: true });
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
        self.ns[m].get(name).map(|e| e.def)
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
                let Some(&m) = self.module_ids.get(&prefix.name) else {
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

    /// Whether `name` is a module of the package.
    pub fn is_module(&self, name: &str) -> bool {
        self.module_ids.contains_key(name)
    }
}
