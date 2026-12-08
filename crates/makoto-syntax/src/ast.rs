//! The span-carrying abstract syntax tree of Makoto 0.1 source files.
//!
//! This module is the interface between the parser and the front end. It follows the grammar
//! of `kotowari/01-language.md` §2 production by production; each type's doc comment names
//! the production it represents.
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
/// enum `a`; resolution decides. Paths of three or more segments are rejected (nested
/// modules are not in 0.1).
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

/// `Attr ::= '#' '[' Ident ( '(' Ident ( ',' Ident )* ')' )? ']'`. The parser accepts only
/// `#[test]` on a `fn`, `#[inline(always)]` on an exec function definition, and
/// `#[derive(Copy)]` on a `struct` (ch. 01 §7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attr {
    pub name: Ident,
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
}

impl ItemKind {
    /// The declared name; `None` for `example` and `use`.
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
            ItemKind::Example(_) | ItemKind::Use(_) => None,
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
        }
    }
}

/// `Fn ::= 'fn' Ident '(' Params? ')' ( '->' Type )? FnClause* ( Block | ';' )`.
///
/// Without a body this is a *contract declaration*, which the parser accepts only in a
/// `.spec.mkt` file; with a body it is accepted only outside one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnItem {
    pub name: Ident,
    pub params: Vec<Param>,
    /// `None` when no `-> T` is written (the function returns `()`).
    pub ret: Option<Type>,
    /// `requires`, `ensures`, `decreases`, `uses`, in source order. At most one `decreases`
    /// and one `uses`.
    pub clauses: Vec<Clause>,
    pub body: Option<Block>,
}

/// `SpecFn ::= 'spec' 'fn' Ident '(' Params? ')' '->' Type SpecFnClause* SpecBlock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecFnItem {
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Type,
    /// `requires` and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    /// The `SpecBlock`; `body.expr.kind` is always [`ExprKind::Block`].
    pub body: SpecExpr,
}

/// `Lemma ::= 'lemma' Ident '(' Params? ')' LemmaClause* ProofBlock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LemmaItem {
    pub name: Ident,
    pub params: Vec<Param>,
    /// `requires`, `ensures` and at most one `decreases`, in source order.
    pub clauses: Vec<Clause>,
    pub body: ProofBlock,
}

/// `Axiom ::= 'axiom' Ident '(' Params? ')' AxiomClause* ';'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomItem {
    pub name: Ident,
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

/// `Struct ::= 'struct' Ident '{' ( Field ( ',' Field )* ','? )? '}'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructItem {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
}

/// `Field ::= 'pub'? Ident ':' Type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDecl {
    pub vis: Visibility,
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

/// `Enum ::= 'enum' Ident '{' Ident ( ',' Ident )* ','? '}'` — fieldless, at least one
/// variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumItem {
    pub name: Ident,
    pub variants: Vec<Ident>,
}

/// `TypeAlias ::= 'type' Ident '=' Type ( 'where' SpecExpr )? ';'`. With a `where`
/// predicate it is a refinement alias; `self` is legal only inside that predicate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAliasItem {
    pub name: Ident,
    pub ty: Type,
    pub refinement: Option<SpecExpr>,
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
///              ( ( '==' | '!=' ) SpecExpr )? ';'` (ch. 02 §10.2).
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

/// `( '==' | '!=' ) SpecExpr` of an example.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleOutcome {
    pub cmp: ExampleCmp,
    pub cmp_span: Span,
    /// The returned value.
    pub value: SpecExpr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExampleCmp {
    /// `==`: a positive example — the contract admits this outcome.
    Eq,
    /// `!=`: a negative example — the contract forbids this outcome.
    Ne,
}

/// `Use ::= 'use' Ident '::' Ident ';'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseItem {
    pub module: Ident,
    pub name: Ident,
}

/// `Mod ::= 'mod' Ident ';'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModItem {
    pub name: Ident,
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
    /// `'uses' Ident ( ',' Ident )*` — distinct effect names; only `io` in 0.1.
    Uses(Vec<Ident>),
    /// `'invariant' SpecExpr` (loops only).
    Invariant(SpecExpr),
}

impl ClauseKind {
    pub fn keyword(&self) -> &'static str {
        match self {
            ClauseKind::Requires(_) => "requires",
            ClauseKind::Ensures(_) => "ensures",
            ClauseKind::Decreases(_) => "decreases",
            ClauseKind::Uses(_) => "uses",
            ClauseKind::Invariant(_) => "invariant",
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
    /// A struct, enum or alias name.
    Path(Path),
}

/// `IntType ::= 'i8' | 'i16' | 'i32' | 'i64' | 'u8' | 'u16' | 'u32' | 'u64' | 'usize'`.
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
}

impl IntType {
    pub const ALL: [IntType; 9] = [
        IntType::I8,
        IntType::I16,
        IntType::I32,
        IntType::I64,
        IntType::U8,
        IntType::U16,
        IntType::U32,
        IntType::U64,
        IntType::Usize,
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

/// `While ::= 'while' Cond LoopClause* Block`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhileStmt {
    /// Request unrolling in optimized code.
    pub unroll: bool,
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
    /// `StringLiteral` — only as the whole argument of a call of `print_str`.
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
}

/// An integer literal (ch. 01 §1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntLit {
    /// The value in decimal, without sign or leading zeros (`"0"` for zero), as in Core
    /// (`makoto_core::parse_int`).
    pub value: String,
    pub radix: Radix,
    pub suffix: Option<IntType>,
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

/// `Call ::= Path '(' ( Arg ( ',' Arg )* ','? )? ')'`. Only named functions, lemmas and
/// built-ins are called; there are no function values in 0.1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub callee: Path,
    pub args: Vec<Arg>,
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

/// A struct literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLit {
    pub path: Path,
    /// In source order (any order is legal; all fields are required).
    pub fields: Vec<FieldInit>,
}

/// `Ident ':' Expr` in a struct literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

/// `If ::= 'if' Cond Block ( 'else' ( If | Block ) )?`. In specification mode the blocks
/// are spec blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IfExpr {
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
///            | '-'? IntLiteral | 'true' | 'false'`.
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
}

/// The payload pattern of `Some(…)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SomeBinding {
    /// Binds the payload; scoped to the arm.
    Name(Ident),
    /// `_`: binds nothing. The span is that of `_`.
    Wildcard(Span),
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
