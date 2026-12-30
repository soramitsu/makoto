//! Makoto Core — the single typed intermediate language (`kotowari/03-core.md`).
//!
//! One [`Program`] value is the only input to the reference interpreter, to Ukehi and to the
//! back end. None of them reads the surface AST. This crate is the contract between the front
//! end, which produces Core, and those three consumers.
//!
//! Design rules (ch. 03 §1), which every producer must uphold and every consumer may assume:
//!
//! 1. Evaluation order is explicit: operands are locals or constants, statements run in order.
//! 2. Every operation that can fault carries a [`Site`].
//! 3. Types are explicit and complete.
//! 4. Executable statements and erasable ghost statements are syntactically separate.
//! 5. Names are resolved to identities.
//! 6. Contracts are attached and already expanded.
//!
//! The serde representation of these types, encoded as Makoto canonical JSON, is the canonical
//! serialization of a Core program; its digest is the Core digest recorded in an Ofuda.

mod closed_test;
mod contract_model;
pub mod equivalence;
pub mod refinement;
mod exec;
mod host;
pub use host::*;
mod intrinsics;
pub use intrinsics::*;
pub mod names;
mod spec;
mod ty;

pub use closed_test::{closed_test_assertions, pure_call_closure};
pub use contract_model::{contract_model_bytes, contract_model_digest, vector_model_bytes, vector_model_digest};
pub use contract_model::{scalar_model, ScalarFunction, ScalarModel, ScalarRegion};
pub use contract_model::{control_model, ControlFunction, ControlModel, ControlRegion};
pub use contract_model::{state_model, StateModel};
pub use contract_model::{loop_model, LoopModel, LoopRewrite};
pub use contract_model::{fusion_model, fusion_model_with_failures, FusionModel, FusionRewrite};
pub use exec::*;
pub use spec::*;
pub use ty::*;

use makoto_base::{canon::append_canonical, digest, CanonError, Digest, DigestKind, Span};
use serde::{Deserialize, Serialize};
use std::fmt;

macro_rules! id_type {
    ($(#[$m:meta])* $name:ident) => {
        $(#[$m])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        #[serde(transparent)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

id_type!(
    /// Index into [`Program::types`].
    TypeId
);
id_type!(
    /// Index into [`Program::fns`].
    FnId
);
id_type!(
    /// Index into [`Program::spec_fns`].
    SpecFnId
);
id_type!(
    /// Index into [`Program::lemmas`] (lemmas and axioms).
    LemmaId
);
id_type!(
    /// Index into the `locals` table of the enclosing function, lemma or spec function.
    LocalId
);
id_type!(
    /// A variable bound inside a specification expression (quantifier, `let`, pattern).
    /// Unique within the enclosing item.
    BoundId
);
id_type!(
    /// The site of a statement: dense from 0 within its item, in pre-order over the body,
    /// executable and ghost statements alike (ch. 03 §3.1). Sites are the unit of obligation
    /// identity, fault identity and runtime-check identity.
    Site
);

/// A fully qualified item name: `module::name`. The root module of a 0.1 (binary) package is
/// named `main`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct QName {
    pub module: String,
    pub name: String,
}

impl QName {
    pub fn new(module: impl Into<String>, name: impl Into<String>) -> Self {
        QName { module: module.into(), name: name.into() }
    }
}

impl fmt::Display for QName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.module, self.name)
    }
}

/// A whole checked package, lowered.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Program {
    /// Package name from the manifest.
    pub package: String,
    /// Package-relative paths of the source files, indexed by `Span::file`.
    pub files: Vec<String>,
    pub types: Vec<TypeDef>,
    /// Every `const` item, used or not, with its evaluated value. Informational: uses are
    /// already inlined, and constants raise no obligations (see [`ConstDef`]).
    pub consts: Vec<ConstDef>,
    pub spec_fns: Vec<SpecFn>,
    /// Lemmas and axioms.
    pub lemmas: Vec<Lemma>,
    /// The five output intrinsics first, in [`Intrinsic`] declaration order, then the
    /// package's functions. A package reading stdin appends the input record. [0.2] The
    /// records of the polymorphic `Heap` and `Sync` families, one per instantiation, follow
    /// the user functions, ordered by canonical name (ch. 03 §6.2).
    /// An intrinsic record has module `@builtin`, its source name
    /// (`print_int`, …), `public = true`, `test = false`, `Span::DUMMY`, effect `Io`, no body
    /// and no contract; its one typed parameter, when it has one, is local 0 with origin
    /// `Source { name: "x", shadow: 0 }`, not ghost, not mutable, `Span::DUMMY`.
    pub fns: Vec<Func>,
    pub examples: Vec<Example>,
    /// The root module's `main`. Always present in a valid 0.1 program (binary packages
    /// only); optional in the type so that partial programs can be built in tests.
    pub entry: Option<FnId>,
}

impl Program {
    pub fn ty(&self, id: TypeId) -> &TypeDef {
        &self.types[id.index()]
    }

    pub fn func(&self, id: FnId) -> &Func {
        &self.fns[id.index()]
    }

    pub fn spec_fn(&self, id: SpecFnId) -> &SpecFn {
        &self.spec_fns[id.index()]
    }

    pub fn lemma(&self, id: LemmaId) -> &Lemma {
        &self.lemmas[id.index()]
    }

    /// The canonical serialization (ch. 03 §5).
    pub fn to_canonical_json(&self) -> Result<String, CanonError> {
        // Keep only one table row's JSON tree alive alongside the output.
        // Nested fields, scalar escaping and integer checks use the same
        // canonical encoder as a whole-program serde value.
        fn record(out: &mut String, row: &impl Serialize) -> Result<(), CanonError> {
            let value = serde_json::to_value(row).map_err(|e| CanonError::Syntax(e.to_string()))?;
            append_canonical(out, &value)
        }

        fn table(out: &mut String, rows: &[impl Serialize]) -> Result<(), CanonError> {
            out.push('[');
            for (i, row) in rows.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                record(out, row)?;
            }
            out.push(']');
            Ok(())
        }

        // Exhaustive so a new Program field requires updating the key order here.
        let Program { consts, entry, examples, files, fns, lemmas, package, spec_fns, types } = self;
        let mut out = String::from(r#"{"consts":"#);
        table(&mut out, consts)?;
        out.push_str(r#","entry":"#);
        record(&mut out, entry)?;
        out.push_str(r#","examples":"#);
        table(&mut out, examples)?;
        out.push_str(r#","files":"#);
        table(&mut out, files)?;
        out.push_str(r#","fns":"#);
        table(&mut out, fns)?;
        out.push_str(r#","lemmas":"#);
        table(&mut out, lemmas)?;
        out.push_str(r#","package":"#);
        record(&mut out, package)?;
        out.push_str(r#","spec_fns":"#);
        table(&mut out, spec_fns)?;
        out.push_str(r#","types":"#);
        table(&mut out, types)?;
        out.push('}');
        Ok(out)
    }

    /// The Core digest recorded in an Ofuda.
    pub fn digest(&self) -> Result<Digest, CanonError> {
        Ok(digest(DigestKind::Core, self.to_canonical_json()?.as_bytes()))
    }
}

/// A named type definition.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum TypeDef {
    Struct(StructDef),
    Enum(EnumDef),
    Refine(RefineDef),
}

impl TypeDef {
    pub fn name(&self) -> &QName {
        match self {
            TypeDef::Struct(s) => &s.name,
            TypeDef::Enum(e) => &e.name,
            TypeDef::Refine(r) => &r.name,
        }
    }
}

/// A record type. In 0.2 a struct may also be the Core form of a tuple, a closure
/// environment, a function-type payload or a monomorphised instance (`origin`).
///
/// Canonical form (ch. 03 §6.1): `linear` is omitted when `false` and `origin` when absent,
/// so a 0.1 struct serializes to exactly its 0.1 bytes.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct StructDef {
    pub name: QName,
    pub fields: Vec<FieldDef>,
    /// Declared `#[derive(Copy)]`.
    pub copy: bool,
    /// [0.2] Declared `#[linear]`: values must be consumed explicitly (ch. 03 §6.2).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub linear: bool,
    /// [0.2] The construct this struct was generated from, when it was not declared as a
    /// struct in the source.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<TypeOrigin>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct FieldDef {
    pub name: String,
    pub ty: Ty,
}

/// An enumeration with at least one variant. In 0.1 every variant is fieldless. In 0.2 a
/// variant may carry a payload: `payloads[k]` lists the field types of variant `k`, which a
/// [`Rvalue::Variant`] supplies as operands and [`Proj::Variant`]`(k)` addresses as a record
/// (ch. 03 §6.2).
///
/// Canonical form: `payloads` is omitted when every variant is fieldless, so a 0.1 enum
/// serializes to exactly its 0.1 bytes. It is then empty after deserialization; otherwise
/// it has exactly one (possibly empty) list per variant. Read it through
/// [`EnumDef::payload`], which treats both forms alike.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct EnumDef {
    pub name: QName,
    pub variants: Vec<String>,
    /// [0.2] One list of field types per variant; omitted when all are empty.
    #[serde(default, skip_serializing_if = "all_empty")]
    pub payloads: Vec<Vec<Ty>>,
    /// [0.2] The construct this enum was generated from, when it was not declared as an enum
    /// in the source.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub origin: Option<TypeOrigin>,
    pub span: Span,
}

impl EnumDef {
    /// The payload field types of variant `k`: empty for a fieldless variant, and for every
    /// variant of an enum whose `payloads` is omitted.
    pub fn payload(&self, k: u32) -> &[Ty] {
        self.payloads.get(k as usize).map(Vec::as_slice).unwrap_or(&[])
    }

    /// Whether some variant carries a payload.
    pub fn has_payloads(&self) -> bool {
        !all_empty(&self.payloads)
    }
}

/// [0.2] The source construct a generated struct or enum stands for (ch. 03 §6.1). Instance
/// and synthetic names are described in [`names`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TypeOrigin {
    /// A tuple type `(A, B, …)`: an anonymous struct with fields `0`, `1`, ….
    Tuple,
    /// A closure's environment struct, named `<enclosing item>::{closure#k}`.
    Closure,
    /// A function type's defunctionalised enum, named `{fn#<16 hex>}`.
    FnType,
    /// A monomorphised instance of a generic struct or enum, named `Name<A,B>`.
    Instance,
}

fn all_empty(lists: &[Vec<Ty>]) -> bool {
    lists.iter().all(Vec::is_empty)
}

/// `type A = T where φ;` — the values of `base` satisfying the Boolean predicate `pred`
/// over [`SpecKind::SelfValue`] and constants (`kotowari/02-specification.md` §7).
/// In 0.1 the base is scalar and the predicate is call-free and quantifier-free.
/// In 0.2 it can refine an aggregate, call spec functions and use bounded quantifiers (§11.4).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RefineDef {
    pub name: QName,
    pub base: Ty,
    pub pred: Spec,
    pub span: Span,
}

/// Where a local came from. Generated names are derived from this, never from a free-form
/// string, so that a source identifier can never collide with a compiler temporary.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LocalOrigin {
    /// A source binding. `shadow` distinguishes bindings of the same identifier within one
    /// item: 0 for the first in lowering order, then 1, 2, ….
    Source { name: String, shadow: u32 },
    /// The `n`-th compiler temporary of the item, numbered from 0 in lowering order.
    Temp(u32),
}

/// `const NAME: T = e;` — a record of a constant, kept for reports and tooling only: no
/// consumer of Core derives behaviour or obligations from it.
///
/// Constants are entirely the front end's responsibility. It evaluates each initializer at
/// compile time with the executable semantics of its operators; a reached domain failure is
/// a compile-time error, and so is any refinement predicate met during evaluation — in
/// strict evaluation order, including the element of a zero-length repeat and fields that a
/// projection later discards — that evaluates to false or cannot be decided. A constant
/// declaration therefore raises no proof obligation.
///
/// `value` is the evaluated constant as a closed literal tree of type `ty`: integer and
/// Boolean literals, `Struct`, `Array` (always `Array`, never `Repeat`, also for an empty or
/// repeated array), `Some`, `None`, `Variant`, with a `Coerce` at each scalar leaf whose
/// type is refined.
///
/// A *use* of a constant is lowered to that same literal tree at the use site — scalar
/// leaves at their erased base types, with an ordinary `Coerce` wherever the expected type
/// is refined (which raises its `refinement` obligation at that use, like any coercion);
/// in executable Core the needed temporaries are allocated in left-to-right postorder with
/// the use-site span.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ConstDef {
    pub name: QName,
    pub ty: Ty,
    pub value: Spec,
    pub public: bool,
    pub span: Span,
}

/// A local variable slot of a function, lemma or spec function. Parameters come first.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LocalDecl {
    pub origin: LocalOrigin,
    /// For a reference parameter this is the type of the *referent*.
    pub ty: Ty,
    pub ghost: bool,
    /// Whether the source declared it `mut` (temporaries are assigned exactly once).
    pub mutable: bool,
    pub span: Span,
}

/// Where a contract clause came from (ch. 03 §1 rule 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ClauseOrigin {
    /// Declared in a `.spec.mkt` file: part of the sealed interface.
    SpecFile,
    /// Written on the item itself.
    Inline,
    /// Expanded from a refinement type on a parameter, result or `&mut` referent.
    Refinement,
    /// [0.2] The trusted contract of an intrinsic record, instantiated from
    /// `std::intrinsics` (D-181, ch. 03 §6.2).
    Intrinsic,
}

/// One `requires`, `ensures` or `invariant` clause: a specification expression of type `Bool`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Clause {
    pub prop: Spec,
    pub origin: ClauseOrigin,
    pub span: Span,
}

/// A pure, total specification function.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SpecFn {
    pub name: QName,
    /// Indices into `locals`, in order.
    pub params: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub ret: Ty,
    /// Well-definedness conditions at call sites; not a domain restriction in the logic.
    pub requires: Vec<Clause>,
    pub decreases: Vec<Spec>,
    pub body: Spec,
    /// Whether the body calls the function itself.
    pub recursive: bool,
    /// Defined in a `.spec.mkt` file.
    pub sealed: bool,
    pub public: bool,
    pub span: Span,
}

/// A lemma (`body` present) or an axiom (`body` absent).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Lemma {
    pub name: QName,
    pub params: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub decreases: Vec<Spec>,
    pub body: Option<Vec<GhostStmt>>,
    pub public: bool,
    pub span: Span,
}

impl Lemma {
    pub fn is_axiom(&self) -> bool {
        self.body.is_none()
    }
}

/// An `example` item (`kotowari/02-specification.md` §10.2): a concrete observation checked
/// against the callee's *contract*.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Example {
    /// `module::@example<k>`, `k` counting the module's examples from 1 in textual order.
    /// The `@` cannot occur in a source identifier, so the name cannot collide with an item.
    pub name: QName,
    pub callee: FnId,
    /// One per parameter of the callee, ghost parameters included, in order. Closed constant
    /// expressions.
    pub args: Vec<ExampleArg>,
    /// The returned value in the outcome; `None` when the callee returns `()`.
    pub outcome: Option<Spec>,
    /// `true`: the contract admits this outcome (`==`). `false`: it forbids it (`!=`).
    pub positive: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ExampleArg {
    /// The argument value; for a reference parameter, the referent's value at entry.
    pub before: Spec,
    /// For a `&mut` parameter: the referent's value in the outcome.
    pub after: Option<Spec>,
}
