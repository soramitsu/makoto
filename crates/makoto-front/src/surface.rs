//! Source-substitution facts of a validated program. A Core id belongs only to its own side.
//! Nominal identities, structure projections and variant tags are resolved before comparison.

use crate::env::{Def, Env, Resolved, TypeSrc, VariantShape};
use crate::refs::{References, Site};
use makoto_base::{digest, Digest, DigestKind};
use makoto_core::*;
use makoto_syntax::ast::{self, FileRole};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) mod review;

/// (package owner, source module, source name, declaration kind).
pub type Key = (String, String, String, String);

/// Tuples and Result instances are created by the language, outside the package graph.
/// Keep an actual source module's owner when the same module name is in use.
pub fn include_prelude(owners: &mut BTreeMap<String, String>) {
    owners.entry(crate::env::PRELUDE_MODULE.into()).or_insert_with(|| "@prelude".into());
}

#[derive(Clone, Debug)]
pub struct Surface {
    pub modules: BTreeSet<String>,
    /// The language has one namespace per module.
    pub declarations: BTreeMap<QName, Declaration>,
    /// A source template cannot be compared by looking only at its current instantiations.
    unrepresented_exports: BTreeSet<QName>,
    type_names: Vec<QName>,
    /// Nominal types that can be named through a public declaration or a public alias.
    nameable: BTreeSet<TypeId>,
    /// The natural type clients get at a constant use, after `Env::erase_leaves`.
    constant_use_types: BTreeMap<QName, Ty>,
    slot_sources: BTreeMap<(QName, String), BTreeSet<QName>>,
}

#[derive(Clone, Debug)]
pub struct Declaration {
    pub public: bool,
    /// Available to a spec file in the defining module. External access also requires public.
    pub spec_defined: bool,
    pub binary_entry: bool,
    pub data: Data,
    dependencies: BTreeSet<QName>,
    normalized: Digest,
}

#[derive(Clone, Debug)]
pub enum Data {
    Struct {
        id: TypeId,
        fields: BTreeMap<String, Field>,
        constructible: bool,
        copy: bool,
        linear: bool,
    },
    Enum {
        id: TypeId,
        /// Source Copy eligibility includes the explicit derive on payload enums.
        copy: bool,
        variants: BTreeMap<String, Variant>,
    },
    Refinement {
        id: TypeId,
        base: Ty,
        predicate: Spec,
    },
    Alias {
        target: Ty,
    },
    Constant {
        ty: Ty,
        value: Value,
    },
    Callable(Callable),
    /// Only spec-file examples appear here. Source expressions refer to OLD during replay.
    Example {
        index: usize,
        observation: Example,
        target: QName,
        target_public: bool,
        target_entry: bool,
    },
}

#[derive(Clone, Debug)]
pub struct Field {
    pub ty: Ty,
    pub public: bool,
}

#[derive(Clone, Debug)]
pub struct Variant {
    shape: VariantShape,
    fields: Vec<(String, Ty)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    Integer(String),
    Variant(QName, String, Vec<Value>),
    Some(Box<Value>),
    None,
    Array(Vec<Value>),
    Struct(QName, BTreeMap<String, Value>),
}

#[derive(Clone, Debug)]
pub struct Callable {
    pub subject: Subject,
    pub params: Vec<(ParamMode, Ty)>,
    pub result: Ty,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub contract_cases: BTreeSet<String>,
    /// Both positional case literals and model projections depend on declaration order.
    pub case_layout: BTreeMap<QName, Vec<String>>,
    pub decreases: Vec<Spec>,
    pub effects: Vec<Effect>,
    /// On normal return, Err requires a failed reservation in the call.
    pub err_only_on_alloc_failure: bool,
    pub test: bool,
    pub partial: bool,
    pub axiom: bool,
    pub spec_body: Option<Spec>,
}

impl Callable {
    /// A validated model occupies the entire case list.
    fn contract_model(&self) -> Option<&str> {
        self.contract_cases.first()?.strip_prefix("model:")
    }
}

/// Index or source type in the corresponding validated program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    Function(FnId),
    SpecFunction(SpecFnId),
    Lemma(LemmaId),
    Type(Ty),
    Example(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub key: Key,
    pub rule: String,
    pub old: String,
    pub new: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Unknown {
    pub finding: Finding,
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticEntry {
    pub key: Key,
    /// Route to an anonymous aggregate type within the keyed public declaration.
    pub slot: Option<String>,
    pub skipped: bool,
    pub old_digest: Digest,
    /// None when an old sealed example has been deleted.
    pub new_digest: Option<Digest>,
    pub old: Subject,
    /// For an old example this points to the NEW target, including when the example was deleted.
    pub new: Option<Subject>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Comparison {
    pub breaks: Vec<Finding>,
    pub unknown: Vec<Unknown>,
    pub added_exports: Vec<Key>,
    pub added_modules: Vec<(String, String)>,
    pub entries: Vec<SemanticEntry>,
}

impl Data {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Struct { .. } => "struct",
            Self::Enum { .. } => "enum",
            Self::Refinement { .. } => "refinement",
            Self::Alias { .. } => "alias",
            Self::Constant { .. } => "constant",
            Self::Example { .. } => "example",
            Self::Callable(c) => match c.subject {
                Subject::Function(_) => "fn",
                Subject::SpecFunction(_) => "spec_fn",
                Subject::Lemma(_) if c.axiom => "axiom",
                Subject::Lemma(_) => "lemma",
                _ => unreachable!("callable subject"),
            },
        }
    }

    fn subject(&self) -> Option<Subject> {
        Some(match self {
            Self::Struct { id, .. } => Subject::Type(Ty::Struct(*id)),
            Self::Enum { id, .. } => Subject::Type(Ty::Enum(*id)),
            Self::Refinement { id, .. } => Subject::Type(Ty::Refined(*id)),
            Self::Alias { target } => Subject::Type(target.clone()),
            Self::Callable(c) => c.subject.clone(),
            Self::Example { index, .. } => Subject::Example(*index),
            Self::Constant { .. } => return None,
        })
    }
}

impl Surface {
    pub(crate) fn collect(env: &mut Env, p: &Program, refs: &References) -> Self {
        let mut declarations = BTreeMap::new();
        let mut slot_sources = BTreeMap::new();
        // References are sorted by span. Limit the erased dependencies of a type slot to
        // names used in its source type (including array bounds), independently of clauses.
        let mut record_slot = |name: &QName, slot: String, ty: &ast::Type| {
            let start = refs.references.partition_point(|r| (r.span.file, r.span.lo) < (ty.span.file, ty.span.lo));
            let names: BTreeSet<_> = refs.references[start..]
                .iter()
                .take_while(|r| r.span.file == ty.span.file && r.span.lo < ty.span.hi)
                .filter(|r| r.span.hi <= ty.span.hi)
                .map(|r| refs.items[r.target].name.clone())
                .collect();
            if !names.is_empty() {
                slot_sources.insert((name.clone(), slot), names);
            }
        };
        let mut insert = |name: QName, public, spec_defined, binary_entry, data: Data| {
            let mut norm = Normalizer { p, dependencies: BTreeSet::new(), scope: Vec::new() };
            let tree = node(data.kind(), vec![atom(public), atom(spec_defined), atom(binary_entry), norm.data(&data)]);
            declarations.insert(
                name,
                Declaration {
                    public,
                    spec_defined,
                    binary_entry,
                    data,
                    dependencies: norm.dependencies,
                    normalized: tree.digest("typed-declaration-v1"),
                },
            );
        };
        // The expression checker accepts a transparent alias in a struct literal.
        // A private nominal record can therefore have an external constructor.
        let named_by_alias: BTreeSet<_> = env
            .types
            .iter()
            .filter(|t| t.public())
            .filter_map(|t| match t.resolved.done() {
                Some(Resolved::Alias(Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id))) => Some(*id),
                _ => None,
            })
            .collect();
        let mut nameable = named_by_alias.clone();
        nameable.extend(env.types.iter().filter(|t| t.public()).filter_map(|t| t.core));
        for t in &env.types {
            let name = QName::new(env.module_name(t.src.module), &t.name);
            let public = t.public();
            match t.kind {
                TypeSrc::Struct(s) => {
                    for f in &s.fields {
                        record_slot(&name, format!("field/{}", f.name.name), &f.ty);
                    }
                }
                TypeSrc::Alias(alias) => record_slot(&name, "target".into(), &alias.ty),
                TypeSrc::Enum(_) | TypeSrc::Invariant { .. } => {}
            }
            let data = match (t.resolved.done().expect("resolved type"), t.core) {
                (Resolved::Fields(fs), Some(id)) => {
                    let TypeDef::Struct(s) = p.ty(id) else { unreachable!() };
                    Data::Struct {
                        id,
                        copy: s.copy,
                        linear: s.linear,
                        constructible: (public || named_by_alias.contains(&id)) && fs.iter().all(|f| f.public),
                        fields: fs.iter().map(|f| (f.name.clone(), Field { ty: f.ty.clone(), public: f.public })).collect(),
                    }
                }
                (Resolved::Variants(vs), Some(id)) => Data::Enum {
                    id,
                    copy: env.enum_is_copy(id),
                    variants: vs.iter().map(|v| {
                        let fields = v.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                        (v.name.clone(), Variant { shape: v.shape, fields })
                    }).collect(),
                },
                (Resolved::Base(base), Some(id)) => {
                    let TypeDef::Refine(r) = p.ty(id) else { unreachable!() };
                    Data::Refinement { id, base: base.clone(), predicate: r.pred.clone() }
                }
                (Resolved::Alias(t), None) => Data::Alias { target: t.clone() },
                _ => unreachable!("valid type table"),
            };
            insert(name, public, t.src.role == FileRole::Spec, false, data);
        }
        // Synthetic types follow source types in Core. A signature, clause or example can
        // refer to them just like any other nominal type. They are dependencies, not exports.
        for (i, ty) in p.types.iter().enumerate().skip(env.core_types.len()) {
            let id = TypeId(i as u32);
            nameable.insert(id);
            let data = match ty {
                TypeDef::Struct(s) => Data::Struct {
                    id, copy: s.copy, linear: s.linear, constructible: true,
                    fields: s.fields.iter().map(|f| (f.name.clone(), Field { ty: f.ty.clone(), public: true })).collect(),
                },
                TypeDef::Enum(e) => Data::Enum {
                    id,
                    copy: env.enum_is_copy(id),
                    variants: e.variants.iter().zip(&e.payloads).map(|(name, ts)| {
                        let fields = ts.iter().enumerate().map(|(j, t)| (j.to_string(), t.clone())).collect();
                        (name.clone(), Variant { shape: VariantShape::Tuple, fields })
                    }).collect(),
                },
                TypeDef::Refine(_) => unreachable!("no synthetic refinement types"),
            };
            insert(ty.name().clone(), false, true, false, data);
        }
        // The remaining constants are byte and string literals lent at call sites.
        // They have no declaration in the source namespace.
        for (i, c) in p.consts.iter().take(env.consts.len()).enumerate() {
            record_slot(&c.name, "constant".into(), &env.consts[i].c.ty);
            insert(
                c.name.clone(),
                c.public,
                env.spec_defined(Def::Const(i)),
                false,
                Data::Constant { ty: c.ty.clone(), value: literal(p, &c.value) },
            );
        }
        for (k, &i) in env.mono.order.iter().enumerate() {
            let rec = &env.fns[i];
            let id = Env::fn_id(k);
            let f = p.func(id);
            let head = rec.head().1;
            // [0.2] A receiver is parameter 0 of the Core function and has no written type.
            let off = usize::from(head.self_param.is_some());
            for (j, param) in head.params.iter().enumerate() {
                if f.params[j + off].mode == ParamMode::RefMut {
                    record_slot(&f.name, format!("parameter/{}", j + off), &param.ty);
                }
            }
            if let Some(result) = &head.ret {
                record_slot(&f.name, "result".into(), result);
            }
            let c = Callable {
                subject: Subject::Function(id),
                params: f.params.iter().map(|a| (a.mode, f.locals[a.local.index()].ty.clone())).collect(),
                result: f.ret.clone(),
                requires: f.requires.clone(),
                ensures: f.ensures.clone(),
                contract_cases: f.contract_cases.iter().cloned().collect(),
                case_layout: case_layout(p, f),
                decreases: f.decreases.clone(),
                effects: f.effects.clone(),
                err_only_on_alloc_failure: rec.alloc_error_contract().is_some(),
                test: f.test,
                partial: f.partial,
                axiom: false,
                spec_body: None,
            };
            insert(f.name.clone(), f.public, env.spec_defined(Def::Fn(i)), p.entry == Some(id), Data::Callable(c));
        }
        let params = |ids: &[LocalId], ls: &[LocalDecl]| ids.iter().map(|i| (ParamMode::Value, ls[i.index()].ty.clone())).collect();
        for (i, f) in p.spec_fns.iter().enumerate() {
            let c = Callable {
                subject: Subject::SpecFunction(SpecFnId(i as u32)),
                params: params(&f.params, &f.locals),
                result: f.ret.clone(),
                requires: f.requires.clone(),
                ensures: vec![],
                contract_cases: BTreeSet::new(),
                case_layout: BTreeMap::new(),
                decreases: f.decreases.clone(),
                effects: vec![],
                err_only_on_alloc_failure: false,
                test: false,
                partial: false,
                axiom: false,
                spec_body: Some(f.body.clone()),
            };
            insert(f.name.clone(), f.public, f.sealed, false, Data::Callable(c));
        }
        for (i, l) in p.lemmas.iter().enumerate() {
            let c = Callable {
                subject: Subject::Lemma(LemmaId(i as u32)),
                params: params(&l.params, &l.locals),
                result: Ty::Unit,
                requires: l.requires.clone(),
                ensures: l.ensures.clone(),
                contract_cases: BTreeSet::new(),
                case_layout: BTreeMap::new(),
                decreases: l.decreases.clone(),
                effects: vec![],
                err_only_on_alloc_failure: false,
                test: false,
                partial: false,
                axiom: l.is_axiom(),
                spec_body: None,
            };
            insert(l.name.clone(), l.public, env.spec_defined(Def::Lemma(i)), false, Data::Callable(c));
        }
        let mut example_spans = BTreeMap::new();
        for (i, (src, e)) in env.examples.iter().zip(&p.examples).enumerate() {
            if src.src.role == FileRole::Spec {
                let f = p.func(e.callee);
                example_spans.insert(src.src.item.span, e.name.clone());
                insert(
                    e.name.clone(),
                    false,
                    true,
                    false,
                    Data::Example {
                        index: i,
                        observation: e.clone(),
                        target: f.name.clone(),
                        target_public: f.public,
                        target_entry: Some(e.callee) == p.entry,
                    },
                );
            }
        }
        // Core resolves away transparent aliases and inlines constants. Include their
        // declarations as well as the dependencies visible in the typed trees.
        for reference in &refs.references {
            let name = match reference.site {
                Site::Declaration(i) => Some(&refs.items[i].name),
                Site::Example => example_spans.get(&reference.item_span),
                _ => None,
            };
            if let Some(d) = name.and_then(|n| declarations.get_mut(n)) {
                d.dependencies.insert(refs.items[reference.target].name.clone());
            }
        }
        Self {
            modules: env.module_ids.keys().cloned().collect(),
            unrepresented_exports: refs.items.iter().filter(|i| i.public && !declarations.contains_key(&i.name))
                .map(|i| i.name.clone()).collect(),
            nameable,
            constant_use_types: p.consts.iter().take(env.consts.len()).map(|c| (c.name.clone(), env.erase_leaves(&c.ty))).collect(),
            slot_sources,
            declarations,
            type_names: p.types.iter().map(|t| t.name().clone()).collect(),
        }
    }

    /// Nominal identity of a Core type id on this side.
    pub fn type_name(&self, id: TypeId) -> &QName {
        &self.type_names[id.index()]
    }
}

fn literal(p: &Program, e: &Spec) -> Value {
    match &e.kind {
        SpecKind::Unit => Value::Unit,
        SpecKind::Bool(b) => Value::Bool(*b),
        SpecKind::Int(n) => Value::Integer(n.clone()),
        SpecKind::Some(v) => Value::Some(Box::new(literal(p, v))),
        SpecKind::None => Value::None,
        SpecKind::Array(es) => Value::Array(es.iter().map(|e| literal(p, e)).collect()),
        SpecKind::Coerce(e) => literal(p, e),
        SpecKind::Variant(id, v, payload) => {
            let TypeDef::Enum(t) = p.ty(*id) else { unreachable!() };
            Value::Variant(t.name.clone(), t.variants[*v as usize].clone(), payload.iter().map(|e| literal(p, e)).collect())
        }
        SpecKind::Struct(id, es) => {
            let TypeDef::Struct(t) = p.ty(*id) else { unreachable!() };
            Value::Struct(t.name.clone(), t.fields.iter().zip(es).map(|(f, e)| (f.name.clone(), literal(p, e))).collect())
        }
        _ => unreachable!("validated constant is a literal tree"),
    }
}

// An unambiguous, length-framed term. The declaration digest never includes a Core
// table index, source position, source binder spelling, or raw source bytes.
#[derive(Clone)]
struct Tree(String, Vec<Tree>);
fn atom(x: impl ToString) -> Tree {
    Tree(x.to_string(), vec![])
}
fn node(tag: &str, children: Vec<Tree>) -> Tree {
    Tree(tag.to_owned(), children)
}

impl Tree {
    fn write(&self, out: &mut Vec<u8>) {
        out.extend((self.0.len() as u64).to_be_bytes());
        out.extend(self.0.as_bytes());
        out.extend((self.1.len() as u64).to_be_bytes());
        for c in &self.1 {
            c.write(out);
        }
    }
    fn digest(&self, tag: &str) -> Digest {
        let mut bytes = tag.as_bytes().to_vec();
        bytes.push(0);
        self.write(&mut bytes);
        digest(DigestKind::Definitions, &bytes)
    }
}

impl Value {
    fn tree(&self) -> Tree {
        match self {
            Self::Unit => atom("unit"),
            Self::Bool(b) => node("bool", vec![atom(b)]),
            Self::Integer(i) => node("integer", vec![atom(i)]),
            Self::Variant(q, v, fields) => node("variant", [atom(q), atom(v)].into_iter().chain(fields.iter().map(Self::tree)).collect()),
            Self::None => atom("none"),
            Self::Some(v) => node("some", vec![v.tree()]),
            Self::Array(vs) => node("array", vs.iter().map(Self::tree).collect()),
            Self::Struct(q, fs) => node("struct", vec![atom(q), node("fields", fs.iter().map(|(k, v)| node(k, vec![v.tree()])).collect())]),
        }
    }
}

fn case_layout(p: &Program, f: &Func) -> BTreeMap<QName, Vec<String>> {
    let mut layout = BTreeMap::new();
    if f.contract_cases.is_empty() {
        return layout;
    }
    let model = matches!(f.contract_cases.as_slice(), [s] if s.starts_with("model:"));
    let mut pending: Vec<_> = f.params.iter().map(|x| &f.locals[x.local.index()].ty).collect();
    pending.push(&f.ret);
    while let Some(ty) = pending.pop() {
        match ty.base(p) {
            Ty::Option(t) | Ty::Array(t, _) | Ty::Slice(t) => pending.push(t),
            Ty::Box(t) | Ty::Vec(t) | Ty::Shared(t) if model => pending.push(t),
            Ty::Struct(i) | Ty::Enum(i) => match p.ty(*i) {
                TypeDef::Struct(d) if !layout.contains_key(&d.name) => {
                    layout.insert(d.name.clone(), d.fields.iter().map(|f| f.name.clone()).collect());
                    pending.extend(d.fields.iter().map(|f| &f.ty));
                }
                TypeDef::Enum(d) if !layout.contains_key(&d.name) => {
                    layout.insert(d.name.clone(), d.variants.clone());
                    pending.extend(d.payloads.iter().flatten());
                }
                _ => {}
            },
            _ => {}
        }
    }
    layout
}

struct Normalizer<'a> {
    p: &'a Program,
    dependencies: BTreeSet<QName>,
    /// Lexical depth, independent of the lowering pass's allocation order.
    scope: Vec<BoundId>,
}

impl Normalizer<'_> {
    fn ty(&mut self, t: &Ty) -> Tree {
        match t {
            Ty::Unit => atom("unit"),
            Ty::Bool => atom("bool"),
            Ty::Int(i) => atom(i.name()),
            Ty::BigInt => atom("BigInt"),
            Ty::BigUint => atom("BigUint"),
            Ty::MathInt => atom("int"),
            Ty::MathNat => atom("nat"),
            Ty::Struct(i) | Ty::Enum(i) | Ty::Refined(i) => {
                let q = self.p.ty(*i).name();
                self.dependencies.insert(q.clone());
                let tag = match t {
                    Ty::Struct(_) => "struct",
                    Ty::Enum(_) => "enum",
                    _ => "refinement",
                };
                node(tag, vec![atom(q)])
            }
            Ty::Array(t, n) => node("array", vec![self.ty(t), atom(n)]),
            Ty::Slice(t) => node("slice", vec![self.ty(t)]),
            Ty::Seq(t) => node("seq", vec![self.ty(t)]),
            Ty::Option(t) => node("option", vec![self.ty(t)]),
            Ty::Box(t) => node("box", vec![self.ty(t)]),
            Ty::Vec(t) => node("vec", vec![self.ty(t)]),
            Ty::Shared(t) => node("shared", vec![self.ty(t)]),
            Ty::Mutex(t) => node("mutex", vec![self.ty(t)]),
            Ty::Atomic(t) => node("atomic", vec![self.ty(t)]),
            Ty::Task(t) => node("task", vec![self.ty(t)]),
            Ty::MathSet(t) => node("mathset", vec![self.ty(t)]),
            Ty::MathMap(k, v) => node("map", vec![self.ty(k), self.ty(v)]),
        }
    }

    fn data(&mut self, d: &Data) -> Tree {
        match d {
            Data::Struct { fields, constructible, copy, linear, .. } => node(
                if *linear { "linear-struct" } else { "struct" },
                vec![
                    atom(constructible),
                    atom(copy),
                    node("fields", fields.iter().map(|(k, f)| node(k, vec![atom(f.public), self.ty(&f.ty)])).collect()),
                ],
            ),
            Data::Enum { variants, copy, .. } => node(if *copy { "enum" } else { "affine-enum" }, variants.iter().map(|(name, v)| {
                let tag = match v.shape {
                    VariantShape::Unit => return atom(name),
                    VariantShape::Tuple => "tuple",
                    VariantShape::Named => "named",
                };
                let fields = v.fields.iter().map(|(name, t)| node(name, vec![self.ty(t)])).collect();
                node(name, vec![node(tag, fields)])
            }).collect()),
            Data::Refinement { base, predicate, .. } => node("refinement", vec![self.ty(base), self.expr(predicate)]),
            Data::Alias { target } => self.ty(target),
            Data::Constant { ty, value } => node("const", vec![self.ty(ty), value.tree()]),
            Data::Callable(c) => node(
                if c.partial { "partial-callable" } else if c.err_only_on_alloc_failure { "alloc-checked-callable" } else { "callable" },
                vec![
                    node("params", c.params.iter().map(|(m, t)| node(mode(*m), vec![self.ty(t)])).collect()),
                    self.ty(&c.result),
                    self.clauses(&c.requires),
                    if c.contract_cases.is_empty() {
                        self.clauses(&c.ensures)
                    } else {
                        let (tag, guarantee) = match c.contract_model() {
                            Some(pin) => ("model-contract", atom(pin)),
                            None => ("case-contract", node("equations", c.contract_cases.iter().map(atom).collect())),
                        };
                        let layout = node("layout", c.case_layout.iter().map(|(q, fields)| {
                            node(&q.to_string(), fields.iter().map(atom).collect())
                        }).collect());
                        node(tag, vec![self.clauses(&c.ensures), guarantee, layout])
                    },
                    self.exprs("decreases", &c.decreases),
                    node("effects", c.effects.iter().map(|e| atom(e.name())).collect()),
                    atom(c.test),
                    node("body", c.spec_body.iter().map(|e| self.expr(e)).collect()),
                ],
            ),
            Data::Example { observation: e, target, target_public, target_entry, .. } => {
                self.dependencies.insert(target.clone());
                node(
                    "example",
                    vec![
                        atom(target),
                        atom(target_public),
                        atom(target_entry),
                        atom(e.positive),
                        node(
                            "args",
                            e.args
                                .iter()
                                .map(|a| {
                                    node("arg", vec![self.expr(&a.before), node("after", a.after.iter().map(|e| self.expr(e)).collect())])
                                })
                                .collect(),
                        ),
                        node("result", e.outcome.iter().map(|e| self.expr(e)).collect()),
                    ],
                )
            }
        }
    }

    fn clauses(&mut self, cs: &[Clause]) -> Tree {
        node("clauses", cs.iter().map(|c| self.expr(&c.prop)).collect())
    }

    fn binder(&mut self, b: &Binder) -> Tree {
        let ty = self.ty(&b.ty);
        let range = b.range.iter().flat_map(|r| [self.expr(&r.0), self.expr(&r.1)]).collect();
        self.scope.push(b.id);
        node("binder", vec![ty, node("range", range)])
    }

    fn exprs(&mut self, tag: &str, es: &[Spec]) -> Tree {
        node(tag, es.iter().map(|e| self.expr(e)).collect())
    }

    fn expr(&mut self, e: &Spec) -> Tree {
        use SpecKind::*;
        let kind = match &e.kind {
            Local(id) => node("param", vec![atom(id.0)]),
            Bound(id) => node("bound", vec![atom(self.scope.iter().rposition(|b| b == id).expect("bound in scope"))]),
            SelfValue => atom("self"),
            Result => atom("result"),
            Int(i) => node("int", vec![atom(i)]),
            Bool(b) => node("bool", vec![atom(b)]),
            Unit => atom("unit"),
            IntMin(t) => node("min", vec![atom(t)]),
            IntMax(t) => node("max", vec![atom(t)]),
            Old(a) => node("old", vec![self.expr(a)]),
            Lift(a) => node("lift", vec![self.expr(a)]),
            Coerce(a) => node("coerce", vec![self.expr(a)]),
            Not(a) => node("not", vec![self.expr(a)]),
            Neg(a) => node("neg", vec![self.expr(a)]),
            View(a) => node("view", vec![self.expr(a)]),
            Binary(op, a, b) => node("binary", vec![atom(format!("{op:?}")), self.expr(a), self.expr(b)]),
            Machine(op, t, args) => node("machine", vec![atom(format!("{op:?}")), atom(t), self.exprs("args", args)]),
            BigBits(op, args) => node("bigbits", vec![atom(format!("{op:?}")), self.exprs("args", args)]),
            Field(a, i) => {
                // Only field lookup sees through the owner. Keep the original
                // receiver in the normalized expression and its dependencies.
                let Ty::Struct(id) = a.ty.spec_field_base().base(self.p) else { unreachable!() };
                let TypeDef::Struct(t) = self.p.ty(*id) else { unreachable!() };
                node("field", vec![self.expr(a), atom(&t.fields[*i as usize].name)])
            }
            SeqLen(a) => node("len", vec![self.expr(a)]),
            SeqIndex(a, b) => node("index", vec![self.expr(a), self.expr(b)]),
            SeqPush(a, b) => node("push", vec![self.expr(a), self.expr(b)]),
            SeqConcat(a, b) => node("concat", vec![self.expr(a), self.expr(b)]),
            SeqUpdate(a, b, c) => node("update", vec![self.expr(a), self.expr(b), self.expr(c)]),
            SeqSubrange(a, b, c) => node("subrange", vec![self.expr(a), self.expr(b), self.expr(c)]),
            SeqEmpty => atom("empty"),
            SeqLit(es) => self.exprs("seq", es),
            Call(id, es) => {
                let q = &self.p.spec_fn(*id).name;
                self.dependencies.insert(q.clone());
                node("call", vec![atom(q), self.exprs("args", es)])
            }
            If(a, b, c) => node("if", vec![self.expr(a), self.expr(b), self.expr(c)]),
            Match(a, arms) => {
                let mut children = vec![self.expr(a)];
                for arm in arms {
                    let depth = self.scope.len();
                    let pat = match &arm.pattern {
                        SpecPattern::Some(b) => node("some", b.iter().map(|b| self.binder(b)).collect()),
                        SpecPattern::None => atom("none"),
                        SpecPattern::Variant(v) => {
                            let Ty::Enum(id) = a.ty.base(self.p) else { unreachable!() };
                            let TypeDef::Enum(t) = self.p.ty(*id) else { unreachable!() };
                            node("variant", vec![atom(&t.variants[*v as usize])])
                        }
                        SpecPattern::Int(i) => node("int", vec![atom(i)]),
                        SpecPattern::Bool(b) => node("bool", vec![atom(b)]),
                        SpecPattern::Wildcard => atom("_"),
                        SpecPattern::Bind { variant, binders } => {
                            let Ty::Enum(id) = a.ty.base(self.p) else { unreachable!() };
                            let TypeDef::Enum(t) = self.p.ty(*id) else { unreachable!() };
                            let mut fields = vec![atom(&t.variants[*variant as usize])];
                            fields.extend(binders.iter().map(|b| b.as_ref().map_or_else(|| atom("_"), |b| self.binder(b))));
                            node("bind", fields)
                        }
                    };
                    children.push(node("arm", vec![pat, self.expr(&arm.body)]));
                    self.scope.truncate(depth);
                }
                node("match", children)
            }
            Let(b, v, body) => {
                let v = self.expr(v);
                let b = self.binder(b);
                let body = self.expr(body);
                self.scope.pop();
                node("let", vec![v, b, body])
            }
            Forall(bs, body) | Exists(bs, body) => {
                let depth = self.scope.len();
                let binders = node("binders", bs.iter().map(|b| self.binder(b)).collect());
                let body = self.expr(body);
                self.scope.truncate(depth);
                node(if matches!(e.kind, Forall(..)) { "forall" } else { "exists" }, vec![binders, body])
            }
            Struct(id, es) => {
                let TypeDef::Struct(t) = self.p.ty(*id) else { unreachable!() };
                let fields: BTreeMap<_, _> = t.fields.iter().zip(es).map(|(f, e)| (&f.name, e)).collect();
                node("struct", fields.into_iter().map(|(k, e)| node(k, vec![self.expr(e)])).collect())
            }
            Array(es) => self.exprs("array", es),
            Repeat(a, n) => node("repeat", vec![self.expr(a), atom(n)]),
            Some(a) => node("some", vec![self.expr(a)]),
            None => atom("none"),
            Variant(id, v, payload) if payload.is_empty() => {
                let TypeDef::Enum(t) = self.p.ty(*id) else { unreachable!() };
                node("variant", vec![atom(&t.variants[*v as usize])])
            }
            Variant(id, v, payload) => {
                let TypeDef::Enum(t) = self.p.ty(*id) else { unreachable!() };
                node("variant", vec![atom(&t.variants[*v as usize]), self.exprs("payload", payload)])
            }
            MapEmpty => atom("map-empty"),
            MapInsert(m, k, v) => node("map-insert", vec![self.expr(m), self.expr(k), self.expr(v)]),
            MapRemove(m, k) => node("map-remove", vec![self.expr(m), self.expr(k)]),
            MapGet(m, k) => node("map-get", vec![self.expr(m), self.expr(k)]),
            MapDom(m) => node("map-dom", vec![self.expr(m)]),
            SetEmpty => atom("set-empty"),
            SetInsert(s, x) => node("set-insert", vec![self.expr(s), self.expr(x)]),
            SetRemove(s, x) => node("set-remove", vec![self.expr(s), self.expr(x)]),
            SetContains(s, x) => node("set-contains", vec![self.expr(s), self.expr(x)]),
            SetLen(s) => node("set-len", vec![self.expr(s)]),
            Tag(t) => node("tag", vec![self.expr(t)]),
            Capacity(t) => node("capacity", vec![self.expr(t)]),
        };
        node("typed", vec![self.ty(&e.ty), kind])
    }
}

fn mode(m: ParamMode) -> &'static str {
    match m {
        ParamMode::Value => "value",
        ParamMode::Ref => "shared",
        ParamMode::RefMut => "mutable",
        ParamMode::Ghost => "ghost",
    }
}

/// An executable result can be assigned to a mutable local and retains its full type
/// across a loop cut. A specification result can only be bound immutably.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exposure {
    Input,
    SpecResult,
    Invariant,
}

impl Exposure {
    fn parameter(mode: ParamMode) -> Self {
        if mode == ParamMode::RefMut {
            Self::Invariant
        } else {
            Self::Input
        }
    }
    fn result(subject: &Subject) -> Self {
        if matches!(subject, Subject::Function(_)) {
            Self::Invariant
        } else {
            Self::SpecResult
        }
    }
    fn element(self) -> Self {
        if self == Self::Input {
            Self::Input
        } else {
            Self::Invariant
        }
    }
}

struct World<'a> {
    surface: &'a Surface,
    owners: &'a BTreeMap<String, String>,
}

impl World<'_> {
    fn key(&self, q: &QName, kind: &str) -> Key {
        (self.owners[&q.module].clone(), q.module.clone(), q.name.clone(), kind.into())
    }

    fn ty(&self, t: &Ty) -> String {
        self.source_type(t, false)
    }

    // Preserve struct and enum identity even when comparing the bases of source types.
    fn source_type(&self, t: &Ty, base: bool) -> String {
        match t {
            Ty::Unit => "()".into(),
            Ty::Bool => "bool".into(),
            Ty::Int(i) => i.to_string(),
            Ty::BigInt => "BigInt".into(),
            Ty::BigUint => "BigUint".into(),
            Ty::MathInt => "int".into(),
            Ty::MathNat => if base { "int" } else { "nat" }.into(),
            Ty::Refined(i) if base => {
                let Data::Refinement { base: declared, .. } = &self.surface.declarations[self.surface.type_name(*i)].data else {
                    unreachable!("validated refinement type")
                };
                self.source_type(declared, true)
            }
            Ty::Struct(i) | Ty::Enum(i) | Ty::Refined(i) => {
                let q = self.surface.type_name(*i);
                let kind = self.surface.declarations[q].data.kind();
                format!("{} {}/{q}", kind, self.owners[&q.module])
            }
            Ty::Array(t, n) => format!("[{}; {n}]", self.source_type(t, base)),
            Ty::Slice(t) => format!("[{}]", self.source_type(t, base)),
            Ty::Option(t) => format!("Option<{}>", self.source_type(t, base)),
            Ty::Seq(t) => format!("Seq<{}>", self.source_type(t, base)),
            Ty::Box(t) => format!("Box<{}>", self.source_type(t, base)),
            Ty::Vec(t) => format!("Vec<{}>", self.source_type(t, base)),
            Ty::Shared(t) => format!("Shared<{}>", self.source_type(t, base)),
            Ty::Mutex(t) => format!("Mutex<{}>", self.source_type(t, base)),
            Ty::Atomic(t) => format!("Atomic<{}>", self.source_type(t, base)),
            Ty::Task(t) => format!("Task<{}>", self.source_type(t, base)),
            Ty::MathSet(t) => format!("Set<{}>", self.source_type(t, base)),
            Ty::MathMap(k, v) => format!("Map<{}, {}>", self.source_type(k, base), self.source_type(v, base)),
        }
    }

    fn hidden_type(&self, t: &Ty) -> bool {
        match t {
            Ty::Struct(i) | Ty::Enum(i) | Ty::Refined(i) => !self.surface.nameable.contains(i),
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) | Ty::Seq(t) => self.hidden_type(t),
            Ty::Box(t) | Ty::Vec(t) | Ty::Shared(t) | Ty::Mutex(t) | Ty::Atomic(t) | Ty::Task(t) | Ty::MathSet(t) => self.hidden_type(t),
            Ty::MathMap(k, v) => self.hidden_type(k) || self.hidden_type(v),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => false,
        }
    }

    fn closure(&self, q: &QName) -> Digest {
        let mut pending = vec![q];
        let mut reached = BTreeSet::new();
        while let Some(q) = pending.pop() {
            if reached.insert(q) {
                pending.extend(&self.surface.declarations[q].dependencies);
            }
        }
        let defs = reached
            .into_iter()
            .map(|q| {
                let d = &self.surface.declarations[q];
                // Preserve graph edges even when the same set of definitions is reached by a
                // different route, including source-only alias and constant dependencies.
                node(
                    "definition",
                    vec![
                        atom(&self.owners[&q.module]),
                        // Example ordinals identify OLD obligations but do not identify the
                        // observation. The module, tuple, polarity and dependencies do.
                        if matches!(d.data, Data::Example { .. }) { atom(&q.module) } else { atom(q) },
                        atom(d.data.kind()),
                        atom(d.normalized),
                        node("dependencies", d.dependencies.iter().map(atom).collect()),
                    ],
                )
            })
            .collect();
        node("closure", defs).digest("typed-closure-v1")
    }

    fn slot_dependencies(&self, origin: &(QName, String), leaf: &Ty) -> Tree {
        let constant = matches!(self.surface.declarations[&origin.0].data, Data::Constant { .. });
        let mut pending: Vec<_> = self.surface.slot_sources.get(origin).into_iter().flatten().collect();
        let mut definitions = BTreeMap::new();
        while let Some(q) = pending.pop() {
            if definitions.contains_key(q) {
                continue;
            }
            let declaration = &self.surface.declarations[q];
            let digest = match &declaration.data {
                // The constant's natural type erases the predicate even through a
                // transparent alias. Preserve the alias, its edges and its array bounds.
                Data::Refinement { .. } if constant => continue,
                Data::Alias { .. } if constant => {
                    pending.extend(&declaration.dependencies);
                    node("alias", vec![
                        atom(&self.owners[&q.module]), atom(declaration.normalized),
                        node("dependencies", declaration.dependencies.iter().map(atom).collect()),
                    ]).digest("typed-slot-alias-v1")
                }
                _ => self.closure(q),
            };
            definitions.insert(q, digest);
        }
        if let Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) = leaf {
            let q = self.surface.type_name(*id);
            definitions.entry(q).or_insert_with(|| self.closure(q));
        }
        node("dependencies", definitions.into_iter().map(|(q, digest)| node("definition", vec![atom(q), atom(digest)])).collect())
    }

    /// All anonymous aggregate types whose membership is exposed on a read/write route.
    /// A named parent has its own obligation. Its visible field types may have obligations
    /// in their own right (for instance, a public array field of a privately named record).
    fn aggregate_slots(&self, name: &QName, data: &Data) -> BTreeMap<String, (Ty, Digest)> {
        let mut out = BTreeMap::new();
        // Root slot, source declaration/slot for alias and constant dependencies, and type.
        let roots: Vec<(String, Ty, Exposure)> = match data {
            Data::Struct { id, .. } => vec![(String::new(), Ty::Struct(*id), Exposure::Invariant)],
            Data::Alias { target } => vec![("target".into(), target.clone(), Exposure::Invariant)],
            Data::Constant { .. } => vec![("constant".into(), self.surface.constant_use_types[name].clone(), Exposure::Invariant)],
            Data::Callable(c) => c
                .params
                .iter()
                .enumerate()
                .map(|(i, (mode, t))| (format!("parameter/{i}"), t.clone(), Exposure::parameter(*mode)))
                .chain(std::iter::once(("result".into(), c.result.clone(), Exposure::result(&c.subject))))
                .collect(),
            _ => vec![],
        };
        let mut pending: Vec<_> =
            roots.into_iter().rev().map(|(slot, t, exposure)| (slot.clone(), (name.clone(), slot), t, exposure)).collect();
        let mut visited = BTreeSet::new();
        while let Some((path, origin, t, exposure)) = pending.pop() {
            match &t {
                Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Option(elem) | Ty::Seq(elem) => {
                    // The public alias is already compared as a declaration at its full type.
                    if exposure == Exposure::Invariant && !(matches!(data, Data::Alias { .. }) && path == "target") {
                        let mut leaf = &t;
                        while let Ty::Array(e, _) | Ty::Slice(e) | Ty::Option(e) | Ty::Seq(e) = leaf {
                            leaf = e;
                        }
                        let tree = node("type", vec![atom(self.ty(&t)), self.slot_dependencies(&origin, leaf)]);
                        out.insert(path.clone(), (t.clone(), tree.digest("typed-slot-v1")));
                    }
                    pending.push((format!("{path}/element"), origin, (**elem).clone(), exposure.element()));
                }
                Ty::Struct(id) if visited.insert(*id) => {
                    let q = self.surface.type_name(*id);
                    let Data::Struct { fields, .. } = &self.surface.declarations[q].data else { unreachable!() };
                    for (name, f) in fields.iter().rev().filter(|(_, f)| f.public) {
                        let local = format!("field/{name}");
                        let path = if path.is_empty() { local.clone() } else { format!("{path}/{local}") };
                        pending.push((path, (q.clone(), local), f.ty.clone(), Exposure::Invariant));
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Compare private types only when the same public route exposes them on both sides.
    /// A NEW export could otherwise reuse a private name that the corresponding result stopped exposing.
    /// All such routes expose field access and Copy; invariant positions also expose membership.
    fn reachable_types(&self, new: &World) -> (BTreeSet<QName>, BTreeSet<QName>) {
        fn public_fields<'a>(
            old: &'a BTreeMap<String, Field>, new: &'a BTreeMap<String, Field>,
        ) -> impl Iterator<Item = (&'a Ty, &'a Ty, Exposure)> {
            old.iter().filter_map(|(name, f)| {
                let g = new.get(name)?;
                (f.public && g.public).then_some((&f.ty, &g.ty, Exposure::Invariant))
            })
        }
        fn payload_fields<'a>(
            old: &'a BTreeMap<String, Variant>, new: &'a BTreeMap<String, Variant>,
        ) -> impl Iterator<Item = (&'a Ty, &'a Ty, Exposure)> {
            old.iter().flat_map(|(name, variant)| {
                let next = new.get(name);
                variant.fields.iter().filter_map(move |(field, ty)| {
                    let (_, other) = next?.fields.iter().find(|(n, _)| n == field)?;
                    Some((ty, other, Exposure::Invariant))
                })
            })
        }
        let mut structural = BTreeSet::new();
        let mut invariant = BTreeSet::new();
        let mut pending = Vec::new();
        for (q, d) in &self.surface.declarations {
            let Some(n) = new.surface.declarations.get(q) else { continue };
            if !(d.public && n.public || d.binary_entry && n.binary_entry)
                || self.owners[&q.module] != new.owners[&q.module] || d.data.kind() != n.data.kind()
            {
                continue;
            }
            match (&d.data, &n.data) {
                (Data::Alias { target: t }, Data::Alias { target: u }) => pending.push((t, u, Exposure::Invariant)),
                (Data::Struct { fields, .. }, Data::Struct { fields: gs, .. }) => pending.extend(public_fields(fields, gs)),
                (Data::Enum { variants, .. }, Data::Enum { variants: gs, .. }) => pending.extend(payload_fields(variants, gs)),
                (Data::Refinement { base, .. }, Data::Refinement { base: u, .. }) => pending.push((base, u, Exposure::Invariant)),
                (Data::Constant { .. }, Data::Constant { .. }) => {
                    pending.push((&self.surface.constant_use_types[q], &new.surface.constant_use_types[q], Exposure::Invariant));
                }
                (Data::Callable(c), Data::Callable(next)) => {
                    pending.extend(c.params.iter().zip(&next.params).filter_map(|((m, t), (p, u))| {
                        (m == p).then_some((t, u, Exposure::parameter(*m)))
                    }));
                    pending.push((&c.result, &next.result, Exposure::result(&c.subject)));
                }
                _ => {}
            }
        }
        while let Some((t, u, exposure)) = pending.pop() {
            match (t, u) {
                (Ty::Array(_, n), Ty::Array(_, m)) if n != m => {}
                (Ty::Array(t, _), Ty::Array(u, _)) | (Ty::Seq(t), Ty::Seq(u)) | (Ty::Option(t), Ty::Option(u))
                | (Ty::Slice(t), Ty::Slice(u)) | (Ty::Box(t), Ty::Box(u)) | (Ty::Vec(t), Ty::Vec(u))
                | (Ty::Shared(t), Ty::Shared(u)) | (Ty::Mutex(t), Ty::Mutex(u)) | (Ty::Atomic(t), Ty::Atomic(u))
                | (Ty::Task(t), Ty::Task(u)) | (Ty::MathSet(t), Ty::MathSet(u)) => {
                    pending.push((t, u, exposure.element()));
                }
                (Ty::MathMap(k, t), Ty::MathMap(l, u)) => {
                    pending.push((k, l, exposure.element()));
                    pending.push((t, u, exposure.element()));
                }
                (Ty::Struct(id), Ty::Struct(j)) | (Ty::Enum(id), Ty::Enum(j)) | (Ty::Refined(id), Ty::Refined(j)) => {
                    let q = self.surface.type_name(*id);
                    if q != new.surface.type_name(*j) || self.owners[&q.module] != new.owners[&q.module] {
                        continue;
                    }
                    if exposure == Exposure::Invariant {
                        invariant.insert(q.clone());
                    }
                    if structural.insert(q.clone()) {
                        match (&self.surface.declarations[q].data, &new.surface.declarations[q].data) {
                            (Data::Struct { fields, .. }, Data::Struct { fields: gs, .. }) => pending.extend(public_fields(fields, gs)),
                            (Data::Enum { variants, .. }, Data::Enum { variants: gs, .. }) => pending.extend(payload_fields(variants, gs)),
                            (Data::Refinement { base, .. }, Data::Refinement { base: u, .. }) => pending.push((base, u, exposure)),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        (structural, invariant)
    }
}

impl Comparison {
    fn delta(&mut self, key: &Key, rule: &str, old: impl ToString, new: impl ToString, unknown: Option<&str>) {
        let finding = Finding { key: key.clone(), rule: rule.to_owned(), old: old.to_string(), new: new.to_string() };
        if let Some(reason) = unknown {
            self.unknown.push(Unknown { finding, reason: reason.into() });
        } else {
            self.breaks.push(finding);
        }
    }
}

/// Compare checked sides in the linked module namespace. A missing owner makes the map invalid.
/// Semantic entries are returned for corresponding declarations with matching source signatures.
/// A caller must account for every structural finding before issuing a compatibility verdict.
pub fn compare(
    old: &Surface,
    old_owners: &BTreeMap<String, String>,
    new: &Surface,
    new_owners: &BTreeMap<String, String>,
) -> Result<Comparison, String> {
    for (side, s, owners) in [("old", old, old_owners), ("new", new, new_owners)] {
        if let Some(q) = s.unrepresented_exports.first() {
            return Err(format!("{side} export `{q}` has no source correspondence"));
        }
        for m in &s.modules {
            if !owners.contains_key(m) {
                return Err(format!("{side} module `{m}` lacks an owner"));
            }
        }
        // The closure and aggregate walks require a closed graph. An unrepresented
        // dependency must leave comparison open, never disappear from the skip digest.
        for (q, d) in &s.declarations {
            if q.module != crate::env::PRELUDE_MODULE && !owners.contains_key(&q.module) {
                return Err(format!("{side} declaration `{q}` lacks an owner"));
            }
            if let Some(dep) = d.dependencies.iter().find(|name| !s.declarations.contains_key(*name)) {
                return Err(format!("{side} declaration `{q}` depends on unrepresented `{dep}`"));
            }
        }
        for ((q, slot), names) in &s.slot_sources {
            if let Some(dep) = names.iter().find(|name| !s.declarations.contains_key(*name)) {
                return Err(format!("{side} `{q}` slot `{slot}` depends on unrepresented `{dep}`"));
            }
        }
    }
    let (mut ao, mut bo) = (old_owners.clone(), new_owners.clone());
    include_prelude(&mut ao);
    include_prelude(&mut bo);
    let (old_owners, new_owners) = (&ao, &bo);
    let a = World { surface: old, owners: old_owners };
    let b = World { surface: new, owners: new_owners };
    let mut out = Comparison::default();
    for m in &old.modules {
        let new_owner = new.modules.get(m).map(|m| new_owners[m].as_str());
        if new_owner != Some(old_owners[m].as_str()) {
            let k = (old_owners[m].clone(), m.clone(), String::new(), "module".into());
            out.delta(&k, "module", &old_owners[m], new_owner.unwrap_or("absent"), None);
        }
    }
    for m in &new.modules {
        if !old.modules.contains(m) || old_owners[m] != new_owners[m] {
            out.added_modules.push((new_owners[m].clone(), m.clone()));
        }
    }
    for (q, n) in &new.declarations {
        let retained = old
            .declarations
            .get(q)
            .is_some_and(|d| d.public && d.data.kind() == n.data.kind() && old_owners[&q.module] == new_owners[&q.module]);
        if n.public && !retained {
            out.added_exports.push(b.key(q, n.data.kind()));
        }
    }
    let new_observations: BTreeSet<_> = new
        .declarations
        .iter()
        .filter(|(_, d)| matches!(d.data, Data::Example { target_public: true, .. } | Data::Example { target_entry: true, .. }))
        .map(|(q, _)| b.closure(q))
        .collect();
    let (structural, types) = a.reachable_types(&b);
    for (q, d) in &old.declarations {
        let key = a.key(q, d.data.kind());
        let same_owner = new_owners.get(&q.module) == Some(&key.0);
        let retained = new.declarations.get(q).filter(|_| same_owner);
        if let Data::Example { target, target_public, target_entry, .. } = &d.data {
            if !(*target_public || *target_entry) {
                continue;
            }
            let Some(t) = new.declarations.get(target).filter(|t| {
                t.data.kind() == "fn" && (t.public || t.binary_entry) && old_owners[&target.module] == new_owners[&target.module]
            }) else {
                continue;
            };
            // Unsuitable target signatures already have their own structural finding.
            if !same_signature(&a, &old.declarations[target], &b, t) {
                continue;
            }
            let old_digest = a.closure(q);
            let new_digest = if new_observations.contains(&old_digest) {
                Some(old_digest)
            } else {
                retained.filter(|d| matches!(&d.data,Data::Example { target: new_target, .. } if new_target==target)).map(|_| b.closure(q))
            };
            out.entries.push(SemanticEntry {
                key,
                slot: None,
                skipped: Some(old_digest) == new_digest,
                old_digest,
                new_digest,
                old: d.data.subject().unwrap(),
                new: t.data.subject(),
            });
            continue;
        }
        let exposed = d.public || d.binary_entry;
        if !exposed && !structural.contains(q) && !types.contains(q) {
            continue;
        }
        let Some(n) = retained else {
            if exposed {
                out.delta(&key, "removed", d.data.kind(), "absent", None);
            }
            continue;
        };
        if d.data.kind() != n.data.kind() {
            if exposed {
                out.delta(&key, "kind", d.data.kind(), n.data.kind(), None);
            }
            continue;
        }
        if d.public && !n.public {
            out.delta(&key, "public", true, false, None);
        }
        if d.public && d.spec_defined && !n.spec_defined {
            out.delta(&key, "spec-file-access", true, false, None);
        }
        let compare_entry = compare_data(&a, d, &b, n, q, &key, &mut out);
        if exposed && (n.public || n.binary_entry) {
            let new_slots = b.aggregate_slots(q, &n.data);
            for (slot, (t, old_digest)) in a.aggregate_slots(q, &d.data) {
                if let Some((u, new_digest)) = new_slots.get(&slot) {
                    if a.ty(&t) == b.ty(u) {
                        out.entries.push(SemanticEntry {
                            key: key.clone(),
                            slot: Some(slot),
                            old: Subject::Type(t),
                            new: Some(Subject::Type(u.clone())),
                            old_digest,
                            new_digest: Some(*new_digest),
                            skipped: old_digest == *new_digest,
                        });
                    }
                }
            }
        }
        if compare_entry && (exposed || types.contains(q)) {
            if let Some(old_subject) = d.data.subject() {
                let old_digest = a.closure(q);
                let new_digest = b.closure(q);
                out.entries.push(SemanticEntry {
                    key,
                    slot: None,
                    old_digest,
                    new_digest: Some(new_digest),
                    skipped: old_digest == new_digest,
                    old: old_subject,
                    new: n.data.subject(),
                });
            }
        }
    }
    out.breaks.sort();
    out.unknown.sort();
    out.added_exports.sort();
    out.added_modules.sort();
    out.entries.sort_by(|x, y| (&x.key, &x.slot).cmp(&(&y.key, &y.slot)));
    Ok(out)
}

fn same_signature(a: &World, d: &Declaration, b: &World, n: &Declaration) -> bool {
    let (Data::Callable(x), Data::Callable(y)) = (&d.data, &n.data) else {
        return false;
    };
    x.params.len() == y.params.len()
        && x.params.iter().zip(&y.params).all(|((m, t), (k, u))| m == k && a.ty(t) == b.ty(u))
        && a.ty(&x.result) == b.ty(&y.result)
}

fn compare_source_type(a: &World, t: &Ty, b: &World, u: &Ty, shared: bool, key: &Key, rule: &str, out: &mut Comparison) -> bool {
    let (old, new) = (a.ty(t), b.ty(u));
    if old == new {
        return true;
    }
    let reason = if shared && matches!((t, u), (Ty::Array(t, _), Ty::Slice(u)) if a.source_type(t, true) == b.source_type(u, true)) {
        Some("shared fixed-array to slice correspondence is unestablished")
    } else if a.source_type(t, true) == b.source_type(u, true) {
        Some("the types differ only in refinements of one base")
    } else {
        None
    };
    out.delta(key, rule, old, new, reason);
    false
}

fn compare_data(a: &World, d: &Declaration, b: &World, n: &Declaration, name: &QName, k: &Key, out: &mut Comparison) -> bool {
    match (&d.data, &n.data) {
        (
            Data::Struct { fields: fs, copy, constructible, linear, .. },
            Data::Struct { fields: gs, copy: new_copy, constructible: new_ctor, linear: new_linear, .. },
        ) => {
            if !linear && *new_linear {
                out.delta(k, "linear", false, true, None);
            }
            if *copy && !new_copy {
                out.delta(k, "copy", true, false, None);
            }
            let names: Vec<_> = fs.keys().collect();
            let new_names: Vec<_> = gs.keys().collect();
            if *constructible && (!new_ctor || names != new_names) {
                out.delta(k, "constructor", format!("{names:?}"), if *new_ctor { format!("{new_names:?}") } else { "hidden".into() }, None);
            }
            let mut supported = names == new_names;
            for (name, f) in fs {
                let next = gs.get(name);
                if f.public {
                    if !next.is_some_and(|g| g.public) {
                        out.delta(k, &format!("field-access/{name}"), "public", "hidden or removed", None);
                    }
                    if let Some(g) = next {
                        compare_source_type(a, &f.ty, b, &g.ty, false, k, &format!("field-type/{name}"), out);
                    }
                }
                supported &= next.is_some_and(|g| a.ty(&f.ty) == b.ty(&g.ty));
            }
            if !supported && !*constructible {
                let layout = |w: &World, fs: &BTreeMap<String, Field>| {
                    fs.iter().map(|(name, f)| format!("{name}: {}", w.ty(&f.ty))).collect::<Vec<_>>().join(", ")
                };
                out.delta(
                    k,
                    "representation",
                    layout(a, fs),
                    layout(b, gs),
                    Some("field carriers or names changed in a struct with hidden construction"),
                );
            }
            supported
        }
        (Data::Enum { id, variants, copy }, Data::Enum { variants: gs, copy: new_copy, .. }) => {
            if *copy && !new_copy {
                out.delta(k, "copy", true, false, None);
            }
            let hidden = !a.surface.nameable.contains(id);
            if !variants.keys().eq(gs.keys()) {
                out.delta(
                    k,
                    "variants",
                    format!("{:?}", variants.keys().collect::<BTreeSet<_>>()),
                    format!("{:?}", gs.keys().collect::<BTreeSet<_>>()),
                    hidden.then_some("the variants belong to an externally unnameable enum"),
                );
                return false;
            }
            let mut supported = true;
            for (name, v) in variants {
                let w = &gs[name];
                let layout = |v: &Variant| format!("{:?} {:?}", v.shape, v.fields.iter().map(|(n, _)| n).collect::<Vec<_>>());
                if v.shape != w.shape || !v.fields.iter().map(|f| &f.0).eq(w.fields.iter().map(|f| &f.0)) {
                    out.delta(k, &format!("variant-layout/{name}"), layout(v), layout(w),
                        hidden.then_some("the variant belongs to an externally unnameable enum"));
                    supported = false;
                    continue;
                }
                for ((field, t), (_, u)) in v.fields.iter().zip(&w.fields) {
                    supported &= compare_source_type(a, t, b, u, false, k, &format!("variant-type/{name}/{field}"), out);
                }
            }
            supported
        }
        (Data::Refinement { base, .. }, Data::Refinement { base: u, .. }) | (Data::Alias { target: base }, Data::Alias { target: u }) => {
            let rule = if matches!(d.data, Data::Alias { .. }) { "alias-target" } else { "refinement-base" };
            compare_source_type(a, base, b, u, false, k, rule, out)
        }
        (Data::Constant { value, .. }, Data::Constant { value: w, .. }) => {
            let (ty, u) = (&a.surface.constant_use_types[name], &b.surface.constant_use_types[name]);
            let hidden = a.hidden_type(ty) || b.hidden_type(u);
            let (t, u) = (a.ty(ty), b.ty(u));
            if t != u {
                out.delta(k, "constant-type", t, u, hidden.then_some("the changed constant type contains a hidden nominal representation"));
            } else if value != w {
                let public = observable_difference(a, b, value, w);
                out.delta(
                    k,
                    "constant-value",
                    format!("{value:?}"),
                    format!("{w:?}"),
                    (!public).then_some("the evaluated difference lies in a hidden field or across a hidden representation change"),
                );
            }
            false
        }
        (Data::Callable(x), Data::Callable(y)) => {
            if let Some(pin) = x.contract_model() {
                if y.contract_model() != Some(pin) {
                    out.delta(k, "contract-model", pin, y.contract_model().unwrap_or("absent"), None);
                } else if x.case_layout != y.case_layout {
                    out.delta(k, "contract-model-layout", "positional layout", "changed", None);
                }
            } else if !x.contract_cases.is_subset(&y.contract_cases) {
                out.delta(k, "contract-cases", "required", "removed or changed", None);
            } else if !x.contract_cases.is_empty() && x.case_layout != y.case_layout {
                out.delta(k, "contract-case-layout", "positional layout", "changed", None);
            }
            if !x.partial && y.partial {
                out.delta(k, "partial", false, true, None);
            }
            if x.params.len() != y.params.len() {
                out.delta(k, "arity", x.params.len(), y.params.len(), None);
            } else {
                let slots = |w: &World, c: &Callable| c.params.iter().map(|(m, t)| (mode(*m), w.source_type(t, true))).collect::<Vec<_>>();
                let (old, new) = (slots(a, x), slots(b, y));
                if old != new {
                    let (mut a, mut b) = (old.clone(), new.clone());
                    a.sort();
                    b.sort();
                    if a == b {
                        out.delta(k, "parameter-order", format!("{old:?}"), format!("{new:?}"), None);
                    }
                }
            }
            for (i, ((m, t), (p, u))) in x.params.iter().zip(&y.params).enumerate() {
                if m != p {
                    out.delta(k, &format!("parameter-mode/{i}"), mode(*m), mode(*p), None);
                }
                let shared = *m == ParamMode::Ref && *p == ParamMode::Ref;
                compare_source_type(a, t, b, u, shared, k, &format!("parameter-type/{i}"), out);
            }
            compare_source_type(a, &x.result, b, &y.result, false, k, "result-type", out);
            if y.effects.iter().any(|e| !x.effects.contains(e)) {
                out.delta(k, "effects", format!("{:?}", x.effects), format!("{:?}", y.effects), None);
            }
            if x.err_only_on_alloc_failure && !y.err_only_on_alloc_failure {
                out.delta(k, "err-only-on-alloc-failure", "required", "removed", None);
            }
            same_signature(a, d, b, n)
        }
        _ => unreachable!("comparison is keyed by kind"),
    }
}

/// Traverse exactly the projections that a caller can observe on both sides. Structural
/// comparison separately diagnoses the loss of an old projection or an old literal form.
fn observable_difference(a: &World, b: &World, x: &Value, y: &Value) -> bool {
    match (x, y) {
        (Value::Struct(q, fs), Value::Struct(n, gs)) if q == n => {
            let Data::Struct { fields: old, .. } = &a.surface.declarations[q].data else { unreachable!() };
            let Data::Struct { fields: new, .. } = &b.surface.declarations[n].data else { unreachable!() };
            fs.iter().any(|(k, v)| {
                old[k].public
                    && new.get(k).is_some_and(|f| f.public && a.ty(&old[k].ty) == b.ty(&f.ty))
                    && gs.get(k).is_some_and(|w| observable_difference(a, b, v, w))
            })
        }
        (Value::Variant(q, x, xs), Value::Variant(n, y, ys)) if q == n => {
            let Data::Enum { id, .. } = a.surface.declarations[q].data else { unreachable!() };
            a.surface.nameable.contains(&id) && (x != y || xs.iter().zip(ys).any(|(v,w)| observable_difference(a, b, v, w)))
        }
        (Value::Array(xs), Value::Array(ys)) => xs.len() != ys.len() || xs.iter().zip(ys).any(|(v, w)| observable_difference(a, b, v, w)),
        (Value::Some(v), Value::Some(w)) => observable_difference(a, b, v, w),
        _ => x != y,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owned_spec_projections_keep_both_receiver_and_field_in_the_digest() {
        let digest = |owner: &str, field: &str| {
            let src = format!(
                "pub struct Row {{ left: u8, right: u8 }}
                 pub spec fn read(row: {owner}) -> u8 {{ row.{field} }}
                 fn main() {{}}"
            );
            let checked = crate::check_linked_package_as(
                crate::LanguageProfile::V0_2, &[("src/main.mkt", src.as_bytes())], &crate::Options::default(), &[],
            ).unwrap();
            checked.surface.declarations.iter().find(|(name, _)| name.name == "read").unwrap().1.normalized
        };
        let left = digest("Box<Row>", "left");
        assert_ne!(left, digest("Box<Row>", "right"));
        assert_ne!(left, digest("Shared<Box<Row>>", "left"));
        assert_ne!(left, digest("Row", "left"));
    }

    #[test]
    fn losing_copy_on_a_payload_enum_breaks_source_compatibility() {
        let surface = |attrs: &str| {
            let src = format!("{attrs} pub enum Value {{ Number(u8) }} fn main() {{}}");
            let options = crate::Options { package: "probe".into(), ..Default::default() };
            crate::check_linked_package_as(crate::LanguageProfile::V0_2, &[("src/main.mkt", src.as_bytes())], &options, &[])
                .unwrap().surface
        };
        let copy = surface("#[derive(Copy)]");
        let affine = surface("");
        let owners = BTreeMap::from([("main".into(), "probe".into())]);
        let lost = compare(&copy, &owners, &affine, &owners).unwrap();
        assert_eq!(lost.breaks.len(), 1);
        assert_eq!(lost.breaks[0].rule, "copy");
        assert!(lost.entries.iter().any(|e| matches!(e.old, Subject::Type(Ty::Enum(_))) && !e.skipped));
        let gained = compare(&affine, &owners, &copy, &owners).unwrap();
        assert!(gained.breaks.is_empty() && gained.unknown.is_empty());
    }

    #[test]
    fn framing_distinguishes_tags_arity_boundaries_and_order() {
        let args = |xs: &[&str]| xs.iter().map(atom).collect();
        let pair = node("field", args(&["a", "bc"])).digest("test");
        for other in [
            node("field", args(&["ab", "c"])),
            node("field", args(&["bc", "a"])),
            node("variant", args(&["a", "bc"])),
            node("field", vec![node("a", args(&["bc"]))]),
        ] {
            assert_ne!(pair, other.digest("test"));
        }
        assert_eq!(pair, node("field", args(&["a", "bc"])).digest("test"));
    }
}
