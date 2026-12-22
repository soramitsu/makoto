//! The span-carrying abstract syntax tree of Makoto source files: the 0.1 grammar and the
//! additions of the 0.2 services profile.
//!
//! This module is the interface between the parser and the front end. It follows the grammar
//! of `kotowari/01-language.md` §2 production by production, and the additions of ch. 01 §8.2
//! (marked **[0.2]**); each type's doc comment names the production it represents. A 0.1
//! program parses to exactly the tree it parsed to before the 0.2 additions: every new field
//! is empty or `None` for it, and [`crate::profile::constructs_beyond_0_1`] finds every node
//! that a 0.1 front end does not lower.
//!
//! # Conventions
//!
//! * **One node kind per construct, no desugaring.** Parentheses are kept
//!   ([`ExprKind::Paren`]) because they are significant for comparison chains (ch. 01 §2.1)
//!   and for the restrictions of ch. 01 §2.4. A negative literal is
//!   [`ExprKind::Unary`]`{ op: Neg, operand: Int }`: the front end range-checks a unary minus
//!   applied *directly* to an integer literal together with its sign (ch. 01 §3, so `-128i8`
//!   is expressible); everywhere else unary minus is the checked operator. In patterns the
//!   sign is part of [`PatternKind::Int`]. A single comparison is a [`ExprKind::Binary`]; a
//!   run of two or more comparison operators is one [`ExprKind::Chain`] (specification and
//!   context-neutral expressions only).
//! * **Spans everywhere.** Every node carries the half-open byte span of its full source text
//!   in its file ([`Span`]). Operator and keyword spans are kept where a diagnostic may want
//!   to point at them.
//! * **Modes.** Every *syntactic* specification context of ch. 01 §2.2 is rooted at a
//!   [`SpecExpr`]: clause operands, `assert`/`assume` operands, the `where` predicate, the
//!   initializer of a `ghost let`, every expression of a proof block, the arguments and
//!   outcome of an `example`, and the body of a `spec fn`. Everything below a `SpecExpr` was
//!   parsed in specification mode: its blocks are `SpecBlock`s (only non-`mut` `let`
//!   statements and a required tail), its `if`/`match` branches are spec blocks, and all
//!   specification-only syntax (marked ✦ in the docs below) is legal. Plain [`Expr`] fields
//!   outside a `SpecExpr` are executable — with one exception:
//! * **Context-neutral call arguments** (ch. 01 §2.2). The arguments of a call in an
//!   executable context ([`Arg`]) are parsed context-neutrally: the parser accepts the ✦
//!   specification-only syntax and comparison chains anywhere inside them, because an
//!   argument for a `ghost` parameter is a specification expression. The front end MUST
//!   reject that syntax (and chains of two or more comparisons) in an argument whose formal
//!   is not `ghost`. Blocks inside such arguments are parsed as executable blocks.
//! * **Checks already made by the parser** (when it reports no error): the item restrictions
//!   of the file role (ch. 02 §10.1); which clauses each item kind takes, at most one `uses`
//!   and one `decreases`; effect names (`io` only) and their distinctness; attribute names,
//!   arguments and the item kind they apply to; `result` only in `ensures` clauses of exec
//!   `fn` items and never inside `old`; `self` only in a `where` predicate; ✦ syntax only in
//!   specification or context-neutral positions; no comparison chain in executable
//!   expressions; `unreachable` not in specifications; reference types only as the outermost
//!   type of an exec function parameter; borrows only as executable call arguments and only
//!   of places built from a name and field selections; assignment targets are places (a path,
//!   field selections and indexing); string literals only as the whole argument of a call of
//!   `print_str`; distinct binder names in one quantifier; `ghost let` and proof `let` not
//!   `mut`. Everything that needs name resolution or types is left to the front end.
//! * **Bounded depth.** The parser refuses input nested deeper than 64 levels (each nested
//!   expression, type or block counts one, and so does each operator of an operator, cast or
//!   postfix chain; `codes::TOO_DEEP`). Every tree it returns therefore has depth below a few
//!   hundred nodes, and recursive passes over it need no depth guard of their own.
//! * **Partial trees.** When the returned diagnostics contain an error, the tree is
//!   incomplete (items or statements with fatal errors are omitted) and may violate the
//!   invariants above. The front end must not lower a file with parse errors.
//! * **[0.2] checks.** In 0.2 the parser also accepts: the effects `alloc fs net time rand env
//!   thread`; `self` in the signature, clauses and body of a function, spec function or lemma
//!   that declares a receiver; closures (except in specifications); string literals as the
//!   whole argument of any call or method call and as the whole initializer of a `const`;
//!   borrows as a `for` sequence and of places built with tuple fields, indexing, `*` and one
//!   final subslice; reference types also as the outermost type of a closure parameter, a
//!   function type parameter and a `Fn` bound parameter; `&self`/`&mut self` receivers.

pub use makoto_base::Span;

// =============================================================================================
// Files, names, items
// =============================================================================================

/// The role of a source file, from its name (ch. 02 §10.1): `m.mkt` (implementation),
/// `m.spec.mkt` (sealed interface), `m.proof.mkt` (proofs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FileRole {
    /// `name.mkt`.
    Impl,
    /// `name.spec.mkt`.
    Spec,
    /// `name.proof.mkt`.
    Proof,
}

impl FileRole {
    /// The role and module name of a package-relative path with `/` separators, or `None`
    /// when the file name does not end in `.mkt` or its module name would be empty.
    /// `src/codec.spec.mkt` → `(Spec, "codec")`.
    pub fn from_path(path: &str) -> Option<(FileRole, &str)> {
        let name = path.rsplit('/').next().unwrap_or(path);
        let (role, stem) = if let Some(s) = name.strip_suffix(".spec.mkt") {
            (FileRole::Spec, s)
        } else if let Some(s) = name.strip_suffix(".proof.mkt") {
            (FileRole::Proof, s)
        } else if let Some(s) = name.strip_suffix(".mkt") {
            (FileRole::Impl, s)
        } else {
            return None;
        };
        if stem.is_empty() {
            None
        } else {
            Some((role, stem))
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            FileRole::Impl => "impl",
            FileRole::Spec => "spec",
            FileRole::Proof => "proof",
        }
    }
}

/// `File ::= Item*`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    pub role: FileRole,
    /// In source order.
    pub items: Vec<Item>,
    /// The whole file.
    pub span: Span,
}

/// `Ident ::= [A-Za-z_][A-Za-z0-9_]*`, not a reserved word. Contextual words (`io`, `derive`,
/// `Copy`, `test`, `MIN`, `len`, `auto`, …) are ordinary identifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// `Path ::= Ident ( '::' Ident )?`. `a::b` names item `b` of module `a`, or variant `b` of
/// enum `a`; resolution decides. In 0.2 a module prefix may also have the spelling
/// `std::a`, spanning both segments. Package modules remain flat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    /// The `a` of `a::b`; `None` for a single identifier.
    pub prefix: Option<Ident>,
    /// The last segment.
    pub name: Ident,
    pub span: Span,
}

/// A run of `///` doc comments attached to the next item (ch. 01 §1): consecutive doc
/// comments separated only by whitespace, followed only by whitespace before the item's first
/// token (doc comments between an item's attributes and its keyword are attached too). Doc
/// comments anywhere else are ordinary comments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocComment {
    /// The text after `///` of each line, with trailing whitespace removed.
    pub lines: Vec<String>,
    /// From the first `///` to the end of the last line.
    pub span: Span,
}

/// `Attr ::= '#' '[' Ident ( '(' Arg ( ',' Arg )* ')' )? ']'`. Arguments are
/// identifiers or, for contract cases and models, quoted strings. Item-specific
/// checks live in the parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attr {
    pub name: Ident,
    /// Quoted equations of `contract_cases` or the digest of `contract_model`.
    pub cases: Vec<StrLit>,
    /// Empty when the attribute has no parenthesised list.
    pub args: Vec<Ident>,
    pub span: Span,
}

/// `'pub'?`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Private,
    /// The span of the `pub` keyword.
    Pub(Span),
}

impl Visibility {
    pub fn is_pub(self) -> bool {
        matches!(self, Visibility::Pub(_))
    }
}

/// `Item ::= Attr* 'pub'? ( Fn | SpecFn | Lemma | Axiom | Struct | Enum | TypeAlias | Const )
///         | Example | Use | Mod`.
///
/// `example`, `use` and `mod` items never carry attributes or `pub` (the parser rejects
/// them), so for those `attrs` is empty and `vis` is `Private` in an error-free parse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub doc: Option<DocComment>,
    pub attrs: Vec<Attr>,
    pub vis: Visibility,
    pub kind: ItemKind,
    /// From the first attribute (or `pub`, or the keyword) to the end of the item; doc
    /// comments are not included.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Fn(FnItem),
    SpecFn(SpecFnItem),
    Lemma(LemmaItem),
    Axiom(AxiomItem),
    Struct(StructItem),
    Enum(EnumItem),
    TypeAlias(TypeAliasItem),
    Const(ConstItem),
    Example(ExampleItem),
    Use(UseItem),
    Mod(ModItem),
    /// [0.2] `Trait`.
    Trait(TraitItem),
    /// [0.2] `Impl`.
    Impl(ImplItem),
}

impl ItemKind {
    /// The declared name; `None` for `example`, `use` and `impl`.
    pub fn name(&self) -> Option<&Ident> {
        match self {
            ItemKind::Fn(i) => Some(&i.name),
            ItemKind::SpecFn(i) => Some(&i.name),
            ItemKind::Lemma(i) => Some(&i.name),
            ItemKind::Axiom(i) => Some(&i.name),
            ItemKind::Struct(i) => Some(&i.name),
            ItemKind::Enum(i) => Some(&i.name),
            ItemKind::TypeAlias(i) => Some(&i.name),
            ItemKind::Const(i) => Some(&i.name),
            ItemKind::Mod(i) => Some(&i.name),
            ItemKind::Trait(i) => Some(&i.name),
            ItemKind::Example(_) | ItemKind::Use(_) | ItemKind::Impl(_) => None,
        }
    }

    /// The keyword that introduces the item, for messages: `fn`, `spec fn`, `lemma`, ….
    pub fn keyword(&self) -> &'static str {
        match self {
            ItemKind::Fn(_) => "fn",
            ItemKind::SpecFn(_) => "spec fn",
            ItemKind::Lemma(_) => "lemma",
            ItemKind::Axiom(_) => "axiom",
            ItemKind::Struct(_) => "struct",
            ItemKind::Enum(_) => "enum",
            ItemKind::TypeAlias(_) => "type",
            ItemKind::Const(_) => "const",
            ItemKind::Example(_) => "example",
            ItemKind::Use(_) => "use",
            ItemKind::Mod(_) => "mod",
            ItemKind::Trait(_) => "trait",
            ItemKind::Impl(_) => "impl",
        }
    }
}

/// `Fn ::= 'fn' Ident '(' Params? ')' ( '->' Type )? FnClause* ( Block | ';' )`, and in 0.2
/// `'partial'? 'fn' Ident Generics? '(' ( SelfParam ','? )? Params? ')' …` (ch. 01 §8.2).
///
/// Without a body this is a *contract declaration*, which the parser accepts only in a
/// `.spec.mkt` file; with a body it is accepted only outside one. Inside a trait a function
/// without a body is a required method, and the file-role rule does not apply to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnItem {
    /// [0.2] Compile-time only. A constant function never becomes an executable item.
    pub constant: Option<Span>,
    /// [0.2] The span of `partial`, if written (ch. 01 §8.13).
    pub partial: Option<Span>,
    pub name: Ident,
    /// [0.2] `None` when no `<…>` is written.
    pub generics: Option<Generics>,
    /// [0.2] `self`, `&self` or `&mut self`.
    pub self_param: Option<SelfParam>,
    pub params: Vec<Param>,
    /// `None` when no `-> T` is written (the function returns `()`).
    pub ret: Option<Type>,
    /// `requires`, `ensures`, `decreases`, `uses`, in source order. At most one `decreases`
    /// and one `uses`.
    pub clauses: Vec<Clause>,
    pub body: Option<Block>,
}

/// `SpecFn ::= 'spec' 'fn' Ident '(' Params? ')' '->' Type SpecFnClause* SpecBlock`.
///
/// [0.2] With generics and a receiver like [`FnItem`]. Without a body (`;`) it is either a
/// member of a trait or an impl (the vocabulary of a trait, ch. 02 §11.3), or an
/// uninterpreted spec function in a `.spec.mkt` file. The H4 functions of ch. 04 §9.12 are
/// of that second kind; the spec allows them only in `std::intrinsics`, which the front end
/// checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecFnItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    /// [0.2] `&self` of a view function (ch. 02 §11.1).
    pub self_param: Option<SelfParam>,
    pub params: Vec<Param>,
    pub ret: Type,
    /// `requires` and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    /// The `SpecBlock`; `body.expr.kind` is always [`ExprKind::Block`]. `None` inside a trait
    /// or an impl, and for an uninterpreted spec function.
    pub body: Option<SpecExpr>,
}

/// `Lemma ::= 'lemma' Ident '(' Params? ')' LemmaClause* ProofBlock`.
///
/// [0.2] With generics and a receiver like [`FnItem`]; without a proof (`;`) only inside a
/// trait or an impl (a law of a trait, ch. 02 §11.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LemmaItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    /// [0.2]
    pub self_param: Option<SelfParam>,
    pub params: Vec<Param>,
    /// `requires`, `ensures` and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    /// `None` only inside a trait or an impl.
    pub body: Option<ProofBlock>,
}

/// `Axiom ::= 'axiom' Ident '(' Params? ')' AxiomClause* ';'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    pub params: Vec<Param>,
    /// `requires` and `ensures`, in source order.
    pub clauses: Vec<Clause>,
}

/// `Param ::= 'ghost'? Ident ':' Type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    /// The span of `ghost`, if written.
    pub ghost: Option<Span>,
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

/// `Struct ::= 'struct' Ident '{' ( Field ( ',' Field )* ','? )? '}'`, and in 0.2
/// `'struct' Ident Generics? '{' … '}' ( 'invariant' '|' Ident '|' SpecExpr )?` and the tuple
/// struct `'struct' Ident Generics? '(' Type ( ',' Type )* ','? ')' ';'` (ch. 01 §8.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    /// Empty for a tuple struct.
    pub fields: Vec<FieldDecl>,
    /// [0.2] The element types of a tuple struct (never empty); `None` for a struct with
    /// named fields.
    pub tuple: Option<Vec<Type>>,
    /// [0.2] The struct invariant (ch. 02 §11.4).
    pub invariant: Option<StructInvariant>,
}

/// [0.2] `'invariant' '|' Ident '|' SpecExpr` after the fields of a struct. The predicate has
/// no terminator: it ends where the next item begins.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructInvariant {
    pub binder: Ident,
    pub pred: SpecExpr,
    /// From `invariant` to the end of the predicate.
    pub span: Span,
}

/// `Field ::= 'pub'? Ident ':' Type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

/// `Enum ::= 'enum' Ident '{' Ident ( ',' Ident )* ','? '}'` — at least one variant; in 0.2
/// `'enum' Ident Generics? '{' Variant ( ',' Variant )* ','? '}'` (ch. 01 §8.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    pub variants: Vec<Variant>,
}

/// `Variant ::= Ident ( '(' Type ( ',' Type )* ','? ')' | '{' Field ( ',' Field )* ','? '}' )?`.
/// In 0.1 every variant is [`VariantFields::Unit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    pub name: Ident,
    pub fields: VariantFields,
    /// From the name to the end of the payload.
    pub span: Span,
}

/// [0.2] The payload of an enum variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VariantFields {
    /// No payload.
    Unit,
    /// `( Type, … )` — never empty.
    Tuple(Vec<Type>),
    /// `{ Field, … }` — never empty.
    Named(Vec<FieldDecl>),
}

/// `TypeAlias ::= 'type' Ident '=' Type ( 'where' SpecExpr )? ';'`. With a `where`
/// predicate it is a refinement alias; `self` is legal only inside that predicate.
///
/// [0.2] With generics, and the contracted function type
/// `'type' Ident Generics? '=' FnType FnClause* ';'` (ch. 01 §8.2, §8.8): `ty` is a
/// [`TypeKind::Fn`] and `clauses` holds its `requires`, `ensures` and `uses`. A contracted
/// function type exists only as the right-hand side of an alias.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAliasItem {
    pub name: Ident,
    /// [0.2]
    pub generics: Option<Generics>,
    pub ty: Type,
    pub refinement: Option<SpecExpr>,
    /// [0.2] The clauses of a contracted function type; empty otherwise.
    pub clauses: Vec<Clause>,
}

/// `Const ::= 'const' Ident ':' Type '=' Expr ';'`. The initializer is an executable
/// expression that must be a constant expression (ch. 01 §3.2; checked by the front end).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstItem {
    pub name: Ident,
    pub ty: Type,
    pub value: Expr,
}

/// `Example ::= 'example' Path '(' ( ExArg ( ',' ExArg )* ','? )? ')'
///              ( ( 'admits' | 'forbids' | '==' | '!=' ) SpecExpr )? ';'` (ch. 02 §10.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleItem {
    pub callee: Path,
    pub args: Vec<ExampleArg>,
    /// `None` for `example f(…);` (an admitted outcome of a unit function).
    pub outcome: Option<ExampleOutcome>,
}

/// `ExArg ::= SpecExpr ( '=>' SpecExpr )?` — `before => after` for a `&mut` parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleArg {
    /// The argument; for a reference parameter, the referent's value at entry.
    pub before: SpecExpr,
    /// The referent's value in the outcome, for a `&mut` parameter.
    pub after: Option<SpecExpr>,
    pub span: Span,
}

/// A contract observation. Keep the spelling for token-preserving formatting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleOutcome {
    pub cmp: ExampleCmp,
    pub cmp_span: Span,
    /// The returned value.
    pub value: SpecExpr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExampleCmp {
    Admits,
    Forbids,
    Eq,
    Ne,
}

impl ExampleCmp {
    pub fn spelling(self) -> &'static str {
        match self {
            Self::Admits => "admits",
            Self::Forbids => "forbids",
            Self::Eq => "==",
            Self::Ne => "!=",
        }
    }

    pub fn is_positive(self) -> bool {
        matches!(self, Self::Admits | Self::Eq)
    }
}

/// `Use ::= 'use' ( 'std' '::' )? Ident '::' UseNames ';'`. The module has the same
/// representation as the prefix in a [`Path`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseItem {
    pub module: Ident,
    pub names: UseNames,
}

/// Preserve braces even for a one-item list so formatting keeps the source form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseNames {
    One(Ident),
    /// [0.2] A nonempty, comma-separated group. The span includes both braces.
    Group { names: Vec<Ident>, span: Span },
}

impl UseItem {
    pub fn names(&self) -> &[Ident] {
        match &self.names {
            UseNames::One(name) => std::slice::from_ref(name),
            UseNames::Group { names, .. } => names,
        }
    }
}

/// `Mod ::= 'mod' Ident ';'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModItem {
    pub name: Ident,
}

/// [0.2] `Trait ::= 'trait' Ident Generics? ( ':' Bound ( '+' Bound )* )? '{' TraitItem* '}'`,
/// `TraitItem ::= Fn | SpecFn | Lemma` (ch. 01 §8.2, §8.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitItem {
    pub name: Ident,
    pub generics: Option<Generics>,
    /// The supertraits.
    pub bounds: Vec<Bound>,
    /// Each an [`Item`] of kind `Fn`, `SpecFn` or `Lemma`, with no attributes and private
    /// visibility; a function may lack a body (a required method), a spec function or lemma
    /// may lack one too.
    pub items: Vec<Item>,
}

/// [0.2] `Impl ::= 'impl' Generics? ( Path GArgs? 'for' )? Type '{' ImplItem* '}'`,
/// `ImplItem ::= Attr* 'pub'? ( Fn | SpecFn | Lemma )` (ch. 01 §8.2, §8.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplItem {
    pub generics: Option<Generics>,
    /// The implemented trait of `impl Tr for T`; `None` for an inherent impl.
    pub trait_ref: Option<TraitRef>,
    pub self_ty: Type,
    /// Each an [`Item`] of kind `Fn`, `SpecFn` or `Lemma`.
    pub items: Vec<Item>,
}

/// [0.2] `Path GArgs?` naming a trait.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitRef {
    pub path: Path,
    pub args: Option<GenericArgs>,
    pub span: Span,
}

/// [0.2] `Generics ::= '<' GParam ( ',' GParam )* ','? '>'` — never empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    /// From `<` to `>`.
    pub span: Span,
}

/// [0.2] `GParam ::= Ident ( ':' Bound ( '+' Bound )* )? | 'const' Ident ':' 'usize'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericParam {
    pub kind: GenericParamKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericParamKind {
    /// A type parameter and its bounds (possibly none).
    Type { name: Ident, bounds: Vec<Bound> },
    /// `const N: usize` — an array length parameter.
    Const { name: Ident },
}

/// [0.2] `Bound ::= Path GArgs? | ( 'Fn' | 'FnMut' | 'FnOnce' ) '(' ( Type ( ',' Type )* )? ')'
/// ( '->' Type )?`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    pub kind: BoundKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundKind {
    /// A trait.
    Trait(TraitRef),
    /// A closure bound; the parameter types may be references.
    Fn { kind: FnTrait, params: Vec<Type>, ret: Option<Box<Type>> },
}

/// [0.2] The three closure traits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnTrait {
    Fn,
    FnMut,
    FnOnce,
}

impl FnTrait {
    pub fn as_str(self) -> &'static str {
        match self {
            FnTrait::Fn => "Fn",
            FnTrait::FnMut => "FnMut",
            FnTrait::FnOnce => "FnOnce",
        }
    }

    pub fn lookup(s: &str) -> Option<FnTrait> {
        match s {
            "Fn" => Some(FnTrait::Fn),
            "FnMut" => Some(FnTrait::FnMut),
            "FnOnce" => Some(FnTrait::FnOnce),
            _ => None,
        }
    }
}

/// [0.2] `GArgs ::= '<' ( Type | Expr ) ( ',' ( Type | Expr ) )* ','? '>'` — never empty. In
/// an expression it follows `::` (turbofish, ch. 01 §8.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericArgs {
    pub args: Vec<GenericArg>,
    /// From `<` to `>`.
    pub span: Span,
}

/// [0.2] One generic argument. A name is always parsed as a type (resolution decides whether
/// it names a `const` parameter); an expression argument is an integer literal, a negated
/// one, or a block `{ … }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Type(Type),
    Const(Expr),
}

/// [0.2] `SelfParam ::= 'self' | '&' 'self' | '&' 'mut' 'self'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfParam {
    pub kind: SelfKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfKind {
    /// `self`: the receiver by value.
    Value,
    /// `&self`.
    Ref,
    /// `&mut self`.
    RefMut,
}

// =============================================================================================
// Clauses
// =============================================================================================

/// `Requires | Ensures | Decreases | Uses | 'invariant' SpecExpr`. Which clauses an item or
/// loop takes is checked by the parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub kind: ClauseKind,
    /// From the keyword to the end of the clause.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    /// `'requires' SpecExpr`.
    Requires(SpecExpr),
    /// `'ensures' SpecExpr`. `result` may occur only here, and only on an exec `fn`.
    Ensures(SpecExpr),
    /// `'decreases' SpecExpr ( ',' SpecExpr )*` — never empty.
    Decreases(Vec<SpecExpr>),
    /// `'uses' Ident ( ',' Ident )*` — distinct effect names; only `io` in 0.1, and in 0.2 also
    /// `alloc fs net time rand env thread` (ch. 01 §8.11).
    Uses(Vec<Ident>),
    /// `'invariant' SpecExpr` (loops only).
    Invariant(SpecExpr),
    /// [0.2] `'writes' Ident '[' SpecExpr '..' SpecExpr ']'`: the window clause of a host
    /// record (ch. 04 §9.12 H3, ch. 03 §6.2). It is accepted on a `fn` only, and `writes` is
    /// not a keyword. The spec allows it only in `std::intrinsics`; the front end checks that.
    /// Its companion term `written(out)` parses as an ordinary call.
    Writes { buf: Ident, lo: SpecExpr, hi: SpecExpr },
}

impl ClauseKind {
    pub fn keyword(&self) -> &'static str {
        match self {
            ClauseKind::Requires(_) => "requires",
            ClauseKind::Ensures(_) => "ensures",
            ClauseKind::Decreases(_) => "decreases",
            ClauseKind::Uses(_) => "uses",
            ClauseKind::Invariant(_) => "invariant",
            ClauseKind::Writes { .. } => "writes",
        }
    }
}

// =============================================================================================
// Types
// =============================================================================================

/// `Type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeKind {
    /// `bool`.
    Bool,
    /// `IntType`.
    Int(IntType),
    /// `'(' ')'`.
    Unit,
    /// `'[' Type ';' Expr ']'` — the length is an executable constant expression.
    Array { elem: Box<Type>, len: Box<Expr> },
    /// `'&' 'mut'? Type` — only as the outermost type of an exec function parameter.
    Ref { mutable: bool, referent: Box<Type> },
    /// `'&' 'mut'? '[' Type ']'` — only as the outermost type of an exec function parameter.
    SliceRef { mutable: bool, elem: Box<Type> },
    /// `'Option' '<' Type '>'`.
    Option(Box<Type>),
    /// `int` (specification only).
    MathInt,
    /// `nat` (specification only).
    Nat,
    /// `'Seq' '<' Type '>'` (specification only).
    Seq(Box<Type>),
    /// A struct, enum or alias name (and in 0.2 a type parameter or a generic type used
    /// without arguments).
    Path(Path),
    /// [0.2] `'(' Type ',' Type ( ',' Type )* ','? ')'` — two or more elements.
    Tuple(Vec<Type>),
    /// [0.2] `Path GArgs`: a generic instance such as `Vec<u8>` or `Result<T, E>`.
    Instance { path: Path, args: Box<GenericArgs> },
    /// [0.2] `FnType`, optionally `partial`; contracted only as the right-hand side of an
    /// alias ([`TypeAliasItem::clauses`]).
    Fn(FnType),
    /// [0.2] `Self`, inside a trait or an impl.
    SelfType,
    /// [0.2] `str`, behind a reference (ch. 01 §8.6).
    Str,
}

/// [0.2] `FnType ::= 'fn' '(' ( FnTypeParam ( ',' FnTypeParam )* ','? )? ')' ( '->' Type )?`,
/// optionally preceded by `partial` (ch. 01 §8.13).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnType {
    pub partial: Option<Span>,
    pub params: Vec<FnTypeParam>,
    /// `None` when no `-> T` is written (the function returns `()`).
    pub ret: Option<Box<Type>>,
}

/// [0.2] `FnTypeParam ::= ( Ident ':' )? Type`. Named parameters are what the clauses of a
/// contracted function type refer to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnTypeParam {
    pub name: Option<Ident>,
    pub ty: Type,
    pub span: Span,
}

/// `IntType ::= 'i8' | 'i16' | 'i32' | 'i64' | 'u8' | 'u16' | 'u32' | 'u64' | 'usize'`, and
/// in 0.2 `'u128' | 'i128'` (ch. 01 §8.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IntType {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    U128,
    I128,
}

impl IntType {
    pub const ALL: [IntType; 11] = [
        IntType::I8,
        IntType::I16,
        IntType::I32,
        IntType::I64,
        IntType::U8,
        IntType::U16,
        IntType::U32,
        IntType::U64,
        IntType::Usize,
        IntType::U128,
        IntType::I128,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            IntType::I8 => "i8",
            IntType::I16 => "i16",
            IntType::I32 => "i32",
            IntType::I64 => "i64",
            IntType::U8 => "u8",
            IntType::U16 => "u16",
            IntType::U32 => "u32",
            IntType::U64 => "u64",
            IntType::Usize => "usize",
            IntType::U128 => "u128",
            IntType::I128 => "i128",
        }
    }

    pub fn lookup(s: &str) -> Option<IntType> {
        IntType::ALL.into_iter().find(|t| t.as_str() == s)
    }
}

// =============================================================================================
// Blocks and statements
// =============================================================================================

/// `Block ::= '{' Stmt* Expr? '}'`, and, below a [`SpecExpr`],
/// `SpecBlock ::= '{' ( 'let' Ident ( ':' Type )? '=' SpecExpr ';' )* SpecExpr '}'`.
///
/// In a specification block every statement is a [`StmtKind::Let`] without `mut` and `tail`
/// is present.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The expression immediately before `}` with no `;` after it (ch. 01 §2.3).
    pub tail: Option<Box<Expr>>,
    /// From `{` to `}`.
    pub span: Span,
}

/// `Stmt` (ch. 01 §2, §2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    /// Including the terminating `;`, if any.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StmtKind {
    /// `'let' 'mut'? Ident ( ':' Type )? '=' Expr ';'`.
    Let(LetStmt),
    /// `'ghost' 'let' Ident ( ':' Type )? '=' SpecExpr ';'`.
    GhostLet(GhostLetStmt),
    /// `Expr AssignOp Expr ';'`.
    Assign(AssignStmt),
    /// `Expr ';'`, or a complete `if`, `match` or block expression without `;` in a
    /// non-final position.
    Expr(ExprStmt),
    /// `While ::= 'while' Cond LoopClause* Block`.
    While(WhileStmt),
    /// `'return' Expr? ';'`.
    Return(Option<Expr>),
    /// `'assert' SpecExpr ( 'by' Hint )? ';'`.
    Assert(AssertStmt),
    /// `'assume' SpecExpr ';'`.
    Assume(SpecExpr),
    /// `'proof' ProofBlock`.
    Proof(ProofBlock),
    /// [0.2] `Label? 'loop' LoopClause* Block`.
    Loop(LoopStmt),
    /// [0.2] `Label? 'for' ForPat 'in' Expr LoopClause* Block`.
    For(ForStmt),
    /// [0.2] `'break' LabelRef? ';'`.
    Break(Option<Label>),
    /// [0.2] `'continue' LabelRef? ';'`.
    Continue(Option<Label>),
    /// [0.2] `'let' Pattern ( ':' Type )? '=' Expr ( 'else' Block )? ';'` with a pattern that is
    /// not a plain (possibly `mut`) name, or with `else`. `let x = e;` and `let mut x = e;` stay
    /// [`StmtKind::Let`].
    LetPattern(Box<LetPatternStmt>),
}

/// [0.2] `Label ::= '\'' Ident ':'` before a loop, and `LabelRef ::= '\'' Ident` after `break`
/// or `continue`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    /// The name without the quote.
    pub name: String,
    /// The `'name` token (without the `:` of a definition).
    pub span: Span,
}

/// [0.2] `Label? 'loop' LoopClause* Block`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopStmt {
    pub label: Option<Label>,
    /// `invariant` clauses and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    pub body: Block,
}

/// [0.2] `Label? 'for' ForPat 'in' Expr LoopClause* Block`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForStmt {
    pub label: Option<Label>,
    pub pat: ForPat,
    pub iter: ForIter,
    /// `invariant` clauses and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    pub body: Block,
}

/// [0.2] `ForPat ::= Ident | '(' Ident ( ',' Ident )* ')' | '_'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForPat {
    pub kind: ForPatKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForPatKind {
    Name(Ident),
    /// Never empty.
    Tuple(Vec<Ident>),
    Wildcard,
}

/// [0.2] What a `for` loop iterates over (ch. 01 §8.7). The operands are parsed with struct
/// literals disallowed in undelimited position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForIter {
    /// `lo..hi` or `lo..=hi`.
    Range { lo: Box<Expr>, hi: Box<Expr>, inclusive: bool },
    /// `&v` or `&mut v` — a borrowable place.
    Borrow { kind: BorrowKind, place: Box<Expr>, span: Span },
    /// Any other expression: a `Vec` that is consumed, or `v.enumerate()`.
    Expr(Box<Expr>),
}

/// [0.2] A destructuring `let`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LetPatternStmt {
    pub pattern: Pattern,
    pub ty: Option<Type>,
    pub init: Expr,
    /// The `else` block, which must diverge.
    pub else_block: Option<Block>,
}

/// `'let' 'mut'? Ident ( ':' Type )? '=' Expr ';'` — also the `let` of a specification
/// block, where `mutable` is `None` and the initializer is a specification expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LetStmt {
    /// The span of `mut`, if written.
    pub mutable: Option<Span>,
    pub name: Ident,
    pub ty: Option<Type>,
    pub init: Expr,
}

/// `'ghost' 'let' Ident ( ':' Type )? '=' SpecExpr ';'` — an immutable ghost binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GhostLetStmt {
    pub name: Ident,
    pub ty: Option<Type>,
    pub init: SpecExpr,
}

/// `Expr AssignOp Expr ';'`. `place` is syntactically a place: a path followed by field
/// selections and indexing; writability is checked by the front end (ch. 01 §4.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssignStmt {
    pub place: Expr,
    pub op: AssignOp,
    pub op_span: Span,
    pub value: Expr,
}

/// `AssignOp ::= '=' | '+=' | '-=' | '*=' | '/=' | '%=' | '&=' | '|=' | '^=' | '<<=' | '>>='`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

impl AssignOp {
    pub fn as_str(self) -> &'static str {
        match self {
            AssignOp::Assign => "=",
            AssignOp::Add => "+=",
            AssignOp::Sub => "-=",
            AssignOp::Mul => "*=",
            AssignOp::Div => "/=",
            AssignOp::Rem => "%=",
            AssignOp::BitAnd => "&=",
            AssignOp::BitOr => "|=",
            AssignOp::BitXor => "^=",
            AssignOp::Shl => "<<=",
            AssignOp::Shr => ">>=",
        }
    }

    /// The binary operator of a compound assignment; `None` for plain `=`.
    pub fn binary_op(self) -> Option<BinaryOp> {
        Some(match self {
            AssignOp::Assign => return None,
            AssignOp::Add => BinaryOp::Add,
            AssignOp::Sub => BinaryOp::Sub,
            AssignOp::Mul => BinaryOp::Mul,
            AssignOp::Div => BinaryOp::Div,
            AssignOp::Rem => BinaryOp::Rem,
            AssignOp::BitAnd => BinaryOp::BitAnd,
            AssignOp::BitOr => BinaryOp::BitOr,
            AssignOp::BitXor => BinaryOp::BitXor,
            AssignOp::Shl => BinaryOp::Shl,
            AssignOp::Shr => BinaryOp::Shr,
        })
    }
}

/// An expression statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprStmt {
    pub expr: Expr,
    /// Whether a `;` follows. `false` only for a complete `if`, `match` or block expression
    /// (whose normal value the front end must check to be `()`).
    pub semi: bool,
}

/// `While ::= 'while' Cond LoopClause* Block`, and in 0.2
/// `( '#' '[' 'unroll' ']' )? Label? 'while' ( 'let' Pattern '=' )? Cond LoopClause* Block`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhileStmt {
    /// Request unrolling in optimized code.
    pub unroll: bool,
    /// [0.2]
    pub label: Option<Label>,
    /// [0.2] The pattern of `while let Pattern = Expr`; `cond` is then the scrutinee.
    pub let_pattern: Option<Box<Pattern>>,
    /// Parsed with struct literals disallowed in undelimited position (ch. 01 §2.4).
    pub cond: Expr,
    /// `invariant` clauses and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    pub body: Block,
}

/// `'assert' SpecExpr ( 'by' Hint )? ';'`. The proof form
/// `assert forall |x̄| G ==> P by { … };` (ch. 02 §8.1) is an `AssertStmt` whose `expr` is a
/// [`ExprKind::Quant`] `forall` (written without parentheses) and whose hint is a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssertStmt {
    pub expr: SpecExpr,
    pub hint: Option<Hint>,
}

/// `Hint ::= 'auto' | 'arith' | 'bits' | 'compute' | 'unfold' '(' Path ( ',' Path )* ')'
///         | ProofBlock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hint {
    pub kind: HintKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HintKind {
    Auto,
    Arith,
    Bits,
    Compute,
    /// Never empty.
    Unfold(Vec<Path>),
    Block(ProofBlock),
}

/// `ProofBlock ::= '{' ProofStep* '}'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofBlock {
    pub steps: Vec<ProofStep>,
    pub span: Span,
}

/// `ProofStep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofStep {
    pub kind: ProofStepKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofStepKind {
    /// `'assert' SpecExpr ( 'by' Hint )? ';'`.
    Assert(AssertStmt),
    /// `'assume' SpecExpr ';'`.
    Assume(SpecExpr),
    /// `'let' Ident ( ':' Type )? '=' SpecExpr ';'`.
    Let(ProofLet),
    /// `Path '(' ( SpecExpr ( ',' SpecExpr )* ','? )? ')' ';'` — a lemma or axiom call.
    Call(LemmaCall),
    /// `ProofIf`.
    If(ProofIf),
    /// `'match' SpecExpr '{' ( Pattern '=>' ProofBlock ','? )* '}'`.
    Match(ProofMatch),
}

/// `'let' Ident ( ':' Type )? '=' SpecExpr ';'` in a proof block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofLet {
    pub name: Ident,
    pub ty: Option<Type>,
    pub init: SpecExpr,
}

/// A lemma or axiom call statement in a proof block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LemmaCall {
    pub callee: Path,
    pub args: Vec<SpecExpr>,
}

/// `ProofIf ::= 'if' SpecExpr ProofBlock ( 'else' ( ProofIf | ProofBlock ) )?`. The condition
/// is parsed with struct literals disallowed in undelimited position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofIf {
    pub cond: SpecExpr,
    pub then_block: ProofBlock,
    pub else_branch: Option<ProofElse>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofElse {
    If(Box<ProofIf>),
    Block(ProofBlock),
}

/// `'match' SpecExpr '{' ( Pattern '=>' ProofBlock ','? )* '}'` in a proof block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofMatch {
    pub scrutinee: SpecExpr,
    pub arms: Vec<ProofArm>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofArm {
    pub pattern: Pattern,
    pub body: ProofBlock,
    /// Whether a `,` follows the arm in the source (layout only; no meaning).
    pub comma: bool,
    /// From the pattern to the end of the body (without the comma).
    pub span: Span,
}

// =============================================================================================
// Expressions
// =============================================================================================

/// The root of a syntactic specification context (ch. 01 §2.2): everything below was parsed
/// in specification mode. See the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecExpr {
    pub expr: Expr,
}

impl SpecExpr {
    pub fn span(&self) -> Span {
        self.expr.span
    }
}

/// `Expr` (ch. 01 §2.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Expression nodes. ✦ marks specification-only syntax (legal below a [`SpecExpr`] and in
/// context-neutral call arguments).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    /// `IntLiteral`.
    Int(IntLit),
    /// `'true' | 'false'`.
    Bool(bool),
    /// `StringLiteral` — only as the whole argument of a call (in 0.1 only of `print_str`)
    /// and as the whole initializer of a `const` of type `str` (ch. 01 §8.1).
    Str(StrLit),
    /// A byte string literal of type `[u8; N]`.
    ByteString(StrLit),
    /// `'(' ')'`.
    Unit,
    /// `Path` — a variable, constant or enum variant.
    Path(Path),
    /// `Call ::= Path '(' ( Arg ( ',' Arg )* ','? )? ')'`.
    Call(Call),
    /// `IntType '::' ( 'MIN' | 'MAX' )`.
    IntBound { ty: IntType, bound: IntBound },
    /// `'(' Expr ')'`.
    Paren(Box<Expr>),
    /// `'[' ( Expr ( ',' Expr )* ','? )? ']'`.
    Array(Vec<Expr>),
    /// `'[' Expr ';' Expr ']'`.
    Repeat { elem: Box<Expr>, len: Box<Expr> },
    /// `Path '{' ( Ident ':' Expr ( ',' Ident ':' Expr )* ','? )? '}'` — not in undelimited
    /// position of a condition or clause (ch. 01 §2.4).
    StructLit(StructLit),
    /// `'Some' '(' Expr ')'`.
    OptionSome(Box<Expr>),
    /// `'None'`.
    OptionNone,
    /// `If`.
    If(IfExpr),
    /// `Match`.
    Match(MatchExpr),
    /// `Block` (a `SpecBlock` below a [`SpecExpr`]).
    Block(Block),
    /// `'unreachable'` (executable only).
    Unreachable,
    /// ✦ `'old' '(' SpecExpr ')'`.
    Old(Box<Expr>),
    /// ✦ `'result'` — only in `ensures` of an exec `fn`, not inside `old`.
    Result,
    /// ✦ `'self'` — only in the `where` predicate of a refinement alias.
    SelfValue,
    /// ✦ `'Seq' '::' 'empty' '(' ')'`.
    SeqEmpty,
    /// `Postfix '.' Ident`.
    Field { base: Box<Expr>, field: Ident },
    /// `Postfix '[' Expr ']'`.
    Index { base: Box<Expr>, index: Box<Expr> },
    /// `Postfix '.' 'len' '(' ')'`.
    Len(Box<Expr>),
    /// ✦ `Postfix '.' 'update' '(' Expr ',' Expr ')'`.
    SeqUpdate { base: Box<Expr>, index: Box<Expr>, value: Box<Expr> },
    /// ✦ `Postfix '.' 'subrange' '(' Expr ',' Expr ')'`.
    SeqSubrange { base: Box<Expr>, lo: Box<Expr>, hi: Box<Expr> },
    /// ✦ `Postfix '.' 'push' '(' Expr ')'`.
    SeqPush { base: Box<Expr>, value: Box<Expr> },
    /// ✦ `Postfix '.' 'concat' '(' Expr ')'`.
    SeqConcat { base: Box<Expr>, other: Box<Expr> },
    /// Unary `-` and `!` (level 14).
    Unary { op: UnaryOp, op_span: Span, operand: Box<Expr> },
    /// A binary operator (levels 2–12). Comparisons appear here only singly; `<==>` and
    /// `==>` are ✦.
    Binary { op: BinaryOp, op_span: Span, lhs: Box<Expr>, rhs: Box<Expr> },
    /// ✦ A comparison chain `e₀ op₁ e₁ … opₙ eₙ` with `n >= 2` (ch. 01 §2.1): one node whose
    /// meaning is the conjunction of the adjacent comparisons, each operand evaluated once.
    Chain { first: Box<Expr>, rest: Vec<ChainLink> },
    /// `Expr 'as' Type` / `Expr 'as%' Type` (level 13).
    Cast { expr: Box<Expr>, kind: CastKind, kw_span: Span, ty: Type },
    /// ✦ `forall |binders| e`, `exists |binders| e` (level 1).
    Quant(Quant),
    /// [0.2] `'(' Expr ',' Expr ( ',' Expr )* ','? ')'` — two or more elements.
    Tuple(Vec<Expr>),
    /// [0.2] `Postfix '.' IntLiteral` — a tuple or tuple-struct field.
    TupleField { base: Box<Expr>, index: u32, index_span: Span },
    /// [0.2] `Postfix '.' Ident ( '::' GArgs )? '(' ( Arg ( ',' Arg )* ','? )? ')'`.
    MethodCall(MethodCall),
    /// [0.2] `Postfix '?'` — error propagation (executable only).
    Try(Box<Expr>),
    /// [0.2] `Closure` (not in specifications).
    Closure(Box<Closure>),
    /// [0.2] `'*' Unary` — a `Box` payload or the referent of a receiver (level 14).
    Deref(Box<Expr>),
    /// [0.2] ✦ `Postfix '@'` — the view of a `Vec`, array, slice or collection (ch. 02 §11.1).
    View(Box<Expr>),
    /// [0.2] `Postfix '[' Expr? '..' Expr? ']'` — a subslice, legal only as the final
    /// projection of a borrowed place (an executable call argument or a `for` sequence).
    Subslice { base: Box<Expr>, lo: Option<Box<Expr>>, hi: Option<Box<Expr>> },
}

/// Big integers have no fixed width or `::MAX`, so their literal suffixes
/// are distinct from the machine type names accepted by `IntBound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntSuffix {
    Machine(IntType),
    BigInt,
    BigUint,
}

impl IntSuffix {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Machine(t) => t.as_str(),
            Self::BigInt => "BigInt",
            Self::BigUint => "BigUint",
        }
    }
}

/// An integer literal (ch. 01 §1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntLit {
    /// The value in decimal, without sign or leading zeros (`"0"` for zero), as in Core
    /// (`makoto_core::parse_int`).
    pub value: String,
    pub radix: Radix,
    pub suffix: Option<IntSuffix>,
    /// The source text, e.g. `0xFFu8` or `1_000`.
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Radix {
    Bin,
    Oct,
    Dec,
    Hex,
}

/// A string literal: the byte sequence it denotes (ch. 01 §1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrLit {
    /// Source characters as UTF-8, `\xHH` as one byte, `\0` as a zero byte.
    pub bytes: Vec<u8>,
    /// The source text including the quotes.
    pub text: String,
}

/// `IntType '::' ( 'MIN' | 'MAX' )`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntBound {
    Min,
    Max,
}

impl IntBound {
    pub fn as_str(self) -> &'static str {
        match self {
            IntBound::Min => "MIN",
            IntBound::Max => "MAX",
        }
    }
}

/// `Call ::= Path '(' ( Arg ( ',' Arg )* ','? )? ')'`. In 0.1 only named functions, lemmas and
/// built-ins are called. In 0.2 the callee may also be a tuple variant, a tuple struct, or a
/// local of function type, and turbofish arguments `f::<T>(…)` may follow the path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub callee: Path,
    /// [0.2] `::<…>` after the callee.
    pub generics: Option<Box<GenericArgs>>,
    pub args: Vec<Arg>,
}

/// [0.2] `receiver.method::<…>(args)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MethodCall {
    pub receiver: Box<Expr>,
    pub method: Ident,
    pub generics: Option<GenericArgs>,
    pub args: Vec<Arg>,
}

/// [0.2] `Closure ::= 'move'? '|' ( ClosureParam ( ',' ClosureParam )* )? '|'
/// ( '->' Type FnClause* Block | Expr )`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closure {
    /// The span of `move`, if written.
    pub is_move: Option<Span>,
    pub params: Vec<ClosureParam>,
    /// `-> T`; when present, `body` is a [`ExprKind::Block`].
    pub ret: Option<Type>,
    /// `requires`, `ensures` and `uses`, only after `-> T`.
    pub clauses: Vec<Clause>,
    /// An executable expression.
    pub body: Box<Expr>,
}

/// [0.2] `ClosureParam ::= Ident ( ':' Type )?`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureParam {
    pub name: Ident,
    pub ty: Option<Type>,
    pub span: Span,
}

impl Call {
    /// Built-in checked native allocation when used as a mutable loan.
    pub fn is_scratch_bytes(&self) -> bool {
        self.callee.prefix.is_none() && self.callee.name.name == "scratch_bytes"
    }
}

/// `Arg ::= Expr | '&' 'mut'? Expr`. In an executable context the argument is
/// context-neutral (see the module documentation); below a [`SpecExpr`] it is a
/// specification expression and never a borrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub borrow: Option<BorrowKind>,
    /// For a borrow, a place: a path followed by field selections.
    pub expr: Expr,
    /// Including the `&`/`&mut`.
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowKind {
    /// `&p`.
    Shared,
    /// `&mut p`.
    Mut,
}

/// A struct literal (in 0.2 also a struct-like variant `E::V { … }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLit {
    pub path: Path,
    /// In source order (any order is legal; all fields are required without `..base`).
    pub fields: Vec<FieldInit>,
    /// [0.2] The functional update `..base`, after the fields.
    pub base: Option<Box<Expr>>,
}

/// `Ident ':' Expr` in a struct literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

/// `If ::= 'if' Cond Block ( 'else' ( If | Block ) )?`. In specification mode the blocks
/// are spec blocks. [0.2] `if let Pattern = Expr Block …`: `let_pattern` is the pattern and
/// `cond` the scrutinee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IfExpr {
    /// [0.2]
    pub let_pattern: Option<Box<Pattern>>,
    /// Parsed with struct literals disallowed in undelimited position (ch. 01 §2.4).
    pub cond: Box<Expr>,
    pub then_block: Block,
    pub else_branch: Option<Else>,
    /// From `if` to the end of the last branch (same as the enclosing [`Expr`]'s span).
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Else {
    If(Box<IfExpr>),
    Block(Block),
}

/// `Match ::= 'match' Cond '{' Arm* '}'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchExpr {
    /// Parsed with struct literals disallowed in undelimited position.
    pub scrutinee: Box<Expr>,
    pub arms: Vec<Arm>,
}

/// `Arm ::= Pattern '=>' Expr ','?`. A body that begins with `{` is exactly that block
/// ([`ExprKind::Block`]); any other body is followed by `,` when another arm follows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Pattern,
    pub body: Expr,
    /// Whether a `,` follows the arm in the source (layout only; no meaning).
    pub comma: bool,
    /// From the pattern to the end of the body (without the comma).
    pub span: Span,
}

/// `Pattern ::= '_' | 'Some' '(' ( Ident | '_' ) ')' | 'None' | Ident '::' Ident
///            | '-'? IntLiteral | 'true' | 'false'`, and the additions of ch. 01 §8.2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    /// `_`.
    Wildcard,
    /// `Some(name)` or `Some(_)`.
    OptionSome(SomeBinding),
    /// `None`.
    OptionNone,
    /// `Enum::Variant`.
    Variant { enum_name: Ident, variant: Ident },
    /// `-`? integer literal; the sign belongs to the literal for range checking.
    Int { negative: bool, lit: IntLit },
    /// `true` / `false`.
    Bool(bool),
    /// [0.2] A binding `x` or `mut x`, only as a sub-pattern (`SubPat`) or the whole pattern
    /// of a `let`.
    Binding { mutable: Option<Span>, name: Ident },
    /// [0.2] `Path '(' SubPat, … ')'` — a tuple variant, tuple struct, `Ok(…)` or `Err(…)`.
    TupleStruct { path: Path, elems: Vec<Pattern> },
    /// [0.2] `Path '{' Ident ( ':' SubPat )?, … ( ',' '..' )? '}'`.
    Struct { path: Path, fields: Vec<FieldPattern>, rest: bool },
    /// [0.2] `'(' SubPat ',' SubPat, … ')'` — two or more elements.
    Tuple(Vec<Pattern>),
    /// [0.2] `Pattern '|' Pattern …` — two or more alternatives; they bind nothing.
    Or(Vec<Pattern>),
    /// [0.2] `'-'? IntLiteral '..=' '-'? IntLiteral` — inclusive.
    Range { lo: RangeBound, hi: RangeBound },
}

/// [0.2] One end of a range pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeBound {
    pub negative: bool,
    pub lit: IntLit,
    pub span: Span,
}

/// [0.2] `Ident ( ':' SubPat )?` in a struct pattern; without a sub-pattern it binds the field
/// to a variable of the same name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldPattern {
    pub name: Ident,
    pub pattern: Option<Pattern>,
    pub span: Span,
}

/// The payload pattern of `Some(…)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SomeBinding {
    /// Binds the payload; scoped to the arm.
    Name(Ident),
    /// `_`: binds nothing. The span is that of `_`.
    Wildcard(Span),
    /// [0.2] Any other sub-pattern: `Some(mut x)`, `Some((a, b))`, `Some(E::V(x))`, ….
    Pattern(Box<Pattern>),
}

/// One `op eᵢ` link of a comparison chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainLink {
    /// A comparison: `== != < <= > >=`.
    pub op: BinaryOp,
    pub op_span: Span,
    pub operand: Expr,
}

/// Unary operators (level 14).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    /// `-`: checked negation (or part of a negative literal, see the module documentation).
    Neg,
    /// `!`: logical negation on `bool`, bitwise complement on words.
    Not,
}

impl UnaryOp {
    pub fn as_str(self) -> &'static str {
        match self {
            UnaryOp::Neg => "-",
            UnaryOp::Not => "!",
        }
    }
}

/// Binary operators of ch. 01 §2.1 levels 2–12.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    /// ✦ `<==>` (level 2, non-associative).
    Iff,
    /// ✦ `==>` (level 3, right-associative).
    Implies,
    /// `||` (level 4).
    Or,
    /// `&&` (level 5).
    And,
    /// `==` (level 6).
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
    /// `|` (level 7).
    BitOr,
    /// `^` (level 8).
    BitXor,
    /// `&` (level 9).
    BitAnd,
    /// `<<` (level 10).
    Shl,
    /// `>>`.
    Shr,
    /// `<<%`.
    ShlWrap,
    /// `+` (level 11).
    Add,
    /// `-`.
    Sub,
    /// `+%`.
    AddWrap,
    /// `-%`.
    SubWrap,
    /// `*` (level 12).
    Mul,
    /// `/`.
    Div,
    /// `%`.
    Rem,
    /// `*%`.
    MulWrap,
}

impl BinaryOp {
    pub fn as_str(self) -> &'static str {
        match self {
            BinaryOp::Iff => "<==>",
            BinaryOp::Implies => "==>",
            BinaryOp::Or => "||",
            BinaryOp::And => "&&",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::BitOr => "|",
            BinaryOp::BitXor => "^",
            BinaryOp::BitAnd => "&",
            BinaryOp::Shl => "<<",
            BinaryOp::Shr => ">>",
            BinaryOp::ShlWrap => "<<%",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::AddWrap => "+%",
            BinaryOp::SubWrap => "-%",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Rem => "%",
            BinaryOp::MulWrap => "*%",
        }
    }

    /// The precedence level of ch. 01 §2.1 (2 = lowest binary level, 12 = highest).
    pub fn level(self) -> u8 {
        match self {
            BinaryOp::Iff => 2,
            BinaryOp::Implies => 3,
            BinaryOp::Or => 4,
            BinaryOp::And => 5,
            BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => 6,
            BinaryOp::BitOr => 7,
            BinaryOp::BitXor => 8,
            BinaryOp::BitAnd => 9,
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => 10,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::AddWrap | BinaryOp::SubWrap => 11,
            BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::MulWrap => 12,
        }
    }

    pub fn is_comparison(self) -> bool {
        self.level() == 6
    }

    /// `<==>` and `==>` exist only in specifications.
    pub fn is_spec_only(self) -> bool {
        matches!(self, BinaryOp::Iff | BinaryOp::Implies)
    }
}

/// `as` (value-preserving, checked) or `as%` (wrapping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    As,
    AsWrap,
}

impl CastKind {
    pub fn as_str(self) -> &'static str {
        match self {
            CastKind::As => "as",
            CastKind::AsWrap => "as%",
        }
    }
}

/// ✦ `forall |Binders| e` / `exists |Binders| e`. The body extends to the enclosing
/// expression's delimiter, including `by`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quant {
    pub kind: QuantKind,
    /// Never empty; names are distinct.
    pub binders: Vec<Binder>,
    pub body: Box<Expr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantKind {
    Forall,
    Exists,
}

impl QuantKind {
    pub fn as_str(self) -> &'static str {
        match self {
            QuantKind::Forall => "forall",
            QuantKind::Exists => "exists",
        }
    }
}

/// `Binder ::= Ident ':' Type | Ident 'in' Expr '..' Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: Ident,
    pub kind: BinderKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BinderKind {
    /// `x: T` — ranges over the well-formed values of `T`.
    Typed(Type),
    /// `i in lo..hi` — the half-open integer range; earlier binders of the same list are in
    /// scope in the endpoints, this one is not.
    Range { lo: Box<Expr>, hi: Box<Expr> },
}
