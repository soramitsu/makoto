//! Stable diagnostic codes of the lexer, the parser and Misogi (`kotowari/05-toolchain.md` §10).
//!
//! `makoto-syntax` owns the range `E0001`–`E0299` of the front-end letter `E`:
//!
//! * `E0001`–`E0099`: lexical errors (`kotowari/01-language.md` §1);
//! * `E0100`–`E0199`: syntax errors (ch. 01 §2, ch. 02), file-role restrictions
//!   (ch. 02 §10.1) and formatter failures;
//! * `E0200`–`E0299`: constructs outside the 0.1 profile (ch. 06 §1), each reported as
//!   `not supported in 0.1: <feature>` with one code per feature (see [`Unsupported`]);
//!   within it, `E0230`–`E0249` are constructs outside the 0.2 profile (ch. 05 §11.7), each
//!   reported as `not supported in 0.2: <feature>`. The 0.1 codes `E0201`–`E0229` keep their
//!   meaning and a 0.2 front end still issues them for the features ch. 09 §1 keeps
//!   excluded.
//!
//! A code is never reused for a different meaning. Every diagnostic produced by this crate is
//! an error.

// ---------------------------------------------------------------------------------------------
// Lexical errors (ch. 01 §1)
// ---------------------------------------------------------------------------------------------

/// The source file is not well-formed UTF-8 ([`crate::decode_source`]).
pub const INVALID_UTF8: &str = "E0001";
/// The source file starts with a byte-order mark.
pub const BYTE_ORDER_MARK: &str = "E0002";
/// A carriage return that is not followed by a line feed.
pub const BARE_CR: &str = "E0003";
/// A NUL byte anywhere in the source.
pub const NUL_BYTE: &str = "E0004";
/// A character that cannot start any token (outside comments and string literals), including
/// whitespace other than ASCII space, tab, LF and CRLF.
pub const UNEXPECTED_CHAR: &str = "E0005";
/// A `/* … */` comment without its closing `*/` (nesting counted); reported at the opening.
pub const UNTERMINATED_BLOCK_COMMENT: &str = "E0006";
/// A string literal without its closing quote; reported at the opening quote.
pub const UNTERMINATED_STRING: &str = "E0007";
/// An escape other than `\n \r \t \\ \" \0 \xHH` in a string literal; reported at the
/// opening quote, with a label on the escape.
pub const MALFORMED_ESCAPE: &str = "E0008";
/// A malformed integer literal: no digit after a radix prefix, a digit outside the radix, a
/// misplaced `_`, or an unknown suffix. The whole alphanumeric run is one malformed literal.
pub const MALFORMED_INT: &str = "E0009";
/// A byte string would exceed the maximum fixed array length.
pub const BYTE_STRING_TOO_LONG: &str = "E0010";

// ---------------------------------------------------------------------------------------------
// Syntax errors (ch. 01 §2, ch. 02)
// ---------------------------------------------------------------------------------------------

/// Generic parse error: a token that cannot continue the construct being parsed. The message
/// says what was expected.
pub const UNEXPECTED_TOKEN: &str = "E0100";
/// A token that cannot start an item at the top level of a file.
pub const EXPECTED_ITEM: &str = "E0101";
/// A chain of `<==>` (it is non-associative; ch. 01 §2.1 level 2).
pub const IFF_CHAIN: &str = "E0102";
/// More than one unparenthesised comparison operator in an executable expression
/// (ch. 01 §2.1, comparison chains exist only in specifications).
pub const EXEC_COMPARISON_CHAIN: &str = "E0103";
/// A specification-only construct (quantifier, `==>`, `<==>`, `old`, `result`,
/// `Seq::empty()`, `.update/.subrange/.push/.concat`) in an executable context (ch. 01 §2.2).
pub const SPEC_ONLY_IN_EXEC: &str = "E0104";
/// `result` outside an `ensures` clause of an exec function, or inside `old(…)`
/// (ch. 02 §2.2).
pub const MISPLACED_RESULT: &str = "E0105";
/// `self` outside the `where` predicate of a refinement alias (ch. 01 §1).
pub const MISPLACED_SELF: &str = "E0106";
/// A contract or loop clause that the item kind does not take (ch. 01 §2 `FnClause`,
/// `SpecFnClause`, `LemmaClause`, `AxiomClause`, `LoopClause`).
pub const CLAUSE_NOT_ALLOWED: &str = "E0107";
/// A second `uses` or a second `decreases` clause on one item or loop (ch. 01 §2.4).
pub const DUPLICATE_CLAUSE: &str = "E0108";
/// An unknown or duplicate effect name in a `uses` clause (ch. 01 §2.4, §5.1).
pub const BAD_EFFECT: &str = "E0109";
/// A block used as a whole condition or clause operand without parentheses (ch. 01 §2.4).
pub const BLOCK_CONDITION: &str = "E0110";
/// A missing `;` after a statement (ch. 01 §2.3).
pub const MISSING_SEMICOLON: &str = "E0111";
/// A missing `,` after a match arm whose body is not a block, before another arm
/// (ch. 01 §2.3).
pub const MISSING_ARM_COMMA: &str = "E0112";
/// A match arm whose body is an assignment or a `return` without a block (ch. 01 §2.3).
pub const ARM_NEEDS_BLOCK: &str = "E0113";
/// A borrow `&e` / `&mut e` anywhere but as an executable call argument (ch. 01 §2.1 `Arg`,
/// §4.3).
pub const MISPLACED_BORROW: &str = "E0114";
/// A reference or slice type where only an exec function parameter may have one, in a
/// position that is not an excluded 0.1 feature (spec function, lemma and axiom parameters,
/// binder types, cast targets), or an unsized `[T]` not behind `&` (ch. 01 §3, §4.3).
pub const MISPLACED_REFERENCE_TYPE: &str = "E0115";
/// `ghost let mut`, or `let mut` in a proof block: ghost and proof bindings are immutable
/// (ch. 02 §1 rule 1).
pub const IMMUTABLE_GHOST: &str = "E0116";
/// An unknown, malformed, misplaced or duplicate item attribute (ch. 01 §7).
pub const BAD_ATTRIBUTE: &str = "E0117";
/// `pub` or attributes on an `example`, `mod` or `use` item (ch. 01 §2 `Item`).
pub const MODIFIER_NOT_ALLOWED: &str = "E0118";
/// The left operand of an assignment, or the operand of a borrow, is not a place
/// (ch. 01 §2 `Stmt`, §4.3 rule 3).
pub const NOT_A_PLACE: &str = "E0119";
/// A `let` without an initializer (ch. 01 §2 `Stmt`).
pub const LET_WITHOUT_INIT: &str = "E0120";
/// A pattern outside the 0.1 pattern grammar (bare binding, nested `Some`, or-pattern, range
/// pattern, …) (ch. 01 §2 `Pattern`).
pub const BAD_PATTERN: &str = "E0121";
/// An unknown proof hint after `by` (ch. 01 §2 `Hint`).
pub const UNKNOWN_HINT: &str = "E0122";
/// A built-in operation (`len`, `update`, `subrange`, `push`, `concat`, `Seq::empty`) with the
/// wrong number of arguments (ch. 01 §2.1 `Suffix`).
pub const BUILTIN_ARITY: &str = "E0123";
/// `+%=`, `-%=`, `*%=` or `<<%=`: compound assignments of the `%` operators do not exist
/// (ch. 01 §1).
pub const WRAPPING_COMPOUND_ASSIGN: &str = "E0124";
/// A specification block that is not `{ (let x = e;)* e }` (ch. 01 §2 `SpecBlock`).
pub const BAD_SPEC_BLOCK: &str = "E0125";
/// An `enum` with no variant (ch. 01 §2 `Enum`).
pub const EMPTY_ENUM: &str = "E0126";
/// Two binders with the same name in one quantifier binder list (ch. 01 §2.1).
pub const DUPLICATE_BINDER: &str = "E0127";
/// `unreachable` in a specification context (ch. 02 §1 rule 4).
pub const EXEC_ONLY_IN_SPEC: &str = "E0128";
/// Expressions, types or blocks nested deeper (counting each operator of a chain as a level)
/// than the parser's fixed limit of 64 levels. An implementation limit that bounds the depth of
/// every tree, and so the stack of every later recursive pass; not a language rule.
pub const TOO_DEEP: &str = "E0129";

/// An item kind that is not allowed in a file of this role: in `m.spec.mkt` only `spec fn`,
/// `type`, `struct`, `enum`, `const`, `use`, `example` and contract declarations; in
/// `m.proof.mkt` only `lemma`, `axiom`, `spec fn` and `use` (ch. 02 §10.1).
pub const ITEM_NOT_ALLOWED_IN_ROLE: &str = "E0150";
/// A function body in a `.spec.mkt` file, or a function without a body (a contract
/// declaration) outside a `.spec.mkt` file (ch. 02 §10.1).
pub const FN_BODY_ROLE: &str = "E0151";

/// Misogi refused to produce output because its own consistency check failed (the formatted
/// text would not lex, parse or compare equal to the input). This is a defect of the
/// formatter, never of the program; the source is left unchanged.
pub const FORMATTER_INTERNAL: &str = "E0199";

// ---------------------------------------------------------------------------------------------
// Constructs outside the 0.1 profile (ch. 06 §1 "Excluded")
// ---------------------------------------------------------------------------------------------

/// A construct of the full language that 0.1 recognises and rejects. The diagnostic message
/// is exactly `not supported in 0.1: <feature>`; [`Unsupported::Effect`] names the effect.
///
/// [0.2] The variants marked `[0.2]` (`E0230`–`E0234`) are constructs that the 0.2 profile
/// still excludes; their message is `not supported in 0.2: <feature>`
/// ([`Unsupported::is_02_exclusion`]). The 0.1 parser does not issue them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Unsupported {
    /// `E0201` tuples: tuple types and expressions, tuple structs, `.0` fields, tuple patterns.
    Tuples,
    /// `E0202` enums with payloads: `enum E { A(u8) }`, `enum E { A { x: u8 } }`.
    EnumPayloads,
    /// `E0203` `Result<…>`.
    ResultType,
    /// `E0204` generics: type parameters on items, type arguments on paths, turbofish.
    Generics,
    /// `E0205` traits: `trait`, `impl Trait` types.
    Traits,
    /// `E0206` methods and `impl`: `impl` blocks, `self` parameters, method calls other than
    /// the built-in operations.
    Methods,
    /// `E0207` closures and function types: `|x| e`, `fn(T) -> U`.
    Closures,
    /// `E0208` `for` loops.
    ForLoops,
    /// `E0209` `loop`.
    LoopLoops,
    /// `E0210` `break`.
    Break,
    /// `E0211` `continue`.
    Continue,
    /// `E0212` local reference bindings: `let r = &x;`, `let r: &T = …;`.
    LocalReferences,
    /// `E0213` borrowing of elements or subslices: `&a[i]`, `a[i..j]`.
    ElementBorrows,
    /// `E0214` returned or stored references: references in return, field, alias, constant
    /// or element types, and nested references.
    StoredReferences,
    /// `E0215` heap allocation: `Box<…>`, `Vec<…>`, `String<…>`-style types.
    HeapAllocation,
    /// `E0216` strings as values: a string literal anywhere but as the argument of
    /// `print_str`, and the type `str`.
    StringValues,
    /// `E0217` floating point: `1.5`, `2f64`, `f32`, `f64`.
    FloatingPoint,
    /// `E0218` 128-bit and `isize` integers: `i128`, `u128`, `isize` and those suffixes.
    WideIntegers,
    /// `E0219` `partial fn`.
    PartialFn,
    /// `E0220` `trusted fn`.
    TrustedFn,
    /// `E0221` `extern fn` and `extern` blocks.
    ExternFn,
    /// `E0222` raw pointers: `*const T`, `*mut T`.
    RawPointers,
    /// `E0223` macros: `name!(…)`, `macro_rules!`.
    Macros,
    /// `E0224` nested modules: `mod m { … }`, paths with more than two segments.
    NestedModules,
    /// `E0225` Unicode identifiers.
    UnicodeIdentifiers,
    /// `E0226` `char`: the type and character literals.
    CharType,
    /// `E0227` lifetimes: `'a`.
    Lifetimes,
    /// `E0228` effects other than `io` (`alloc fs net time rand env thread ffi hw`).
    Effect,
    /// `E0229` re-exports: `pub use`.
    ReExports,
    /// [0.2] `E0230` `dyn Trait`: trait objects (D-165).
    DynTrait,
    /// [0.2] `E0231` `async` and `await`: tasks are written with `spawn` and blocking calls.
    AsyncAwait,
    /// [0.2] `E0232` associated types and constants in traits and impls.
    AssociatedItems,
    /// [0.2] `E0233` user `Drop` impls (`impl Drop for T`): drops never run program code.
    DropImpls,
    /// [0.2] `E0234` a label in a position other than a loop: `'a: { … }`.
    NonLoopLabels,
}

impl Unsupported {
    /// The stable code of this feature's diagnostic.
    pub fn code(self) -> &'static str {
        use Unsupported::*;
        match self {
            Tuples => "E0201",
            EnumPayloads => "E0202",
            ResultType => "E0203",
            Generics => "E0204",
            Traits => "E0205",
            Methods => "E0206",
            Closures => "E0207",
            ForLoops => "E0208",
            LoopLoops => "E0209",
            Break => "E0210",
            Continue => "E0211",
            LocalReferences => "E0212",
            ElementBorrows => "E0213",
            StoredReferences => "E0214",
            HeapAllocation => "E0215",
            StringValues => "E0216",
            FloatingPoint => "E0217",
            WideIntegers => "E0218",
            PartialFn => "E0219",
            TrustedFn => "E0220",
            ExternFn => "E0221",
            RawPointers => "E0222",
            Macros => "E0223",
            NestedModules => "E0224",
            UnicodeIdentifiers => "E0225",
            CharType => "E0226",
            Lifetimes => "E0227",
            Effect => "E0228",
            ReExports => "E0229",
            DynTrait => "E0230",
            AsyncAwait => "E0231",
            AssociatedItems => "E0232",
            DropImpls => "E0233",
            NonLoopLabels => "E0234",
        }
    }

    /// The feature as named in ch. 06 §1 (the text after `not supported in 0.1: `).
    pub fn feature(self) -> &'static str {
        use Unsupported::*;
        match self {
            Tuples => "tuples",
            EnumPayloads => "enums with payloads",
            ResultType => "`Result`",
            Generics => "generics",
            Traits => "traits",
            Methods => "methods and `impl`",
            Closures => "closures and function types",
            ForLoops => "`for` loops",
            LoopLoops => "`loop`",
            Break => "`break`",
            Continue => "`continue`",
            LocalReferences => "local reference bindings",
            ElementBorrows => "borrowing of elements or subslices",
            StoredReferences => "returned or stored references",
            HeapAllocation => "heap allocation",
            StringValues => "strings as values",
            FloatingPoint => "floating point",
            WideIntegers => "128-bit and `isize` integers",
            PartialFn => "`partial fn`",
            TrustedFn => "`trusted fn`",
            ExternFn => "`extern fn`",
            RawPointers => "raw pointers",
            Macros => "macros",
            NestedModules => "nested modules",
            UnicodeIdentifiers => "Unicode identifiers",
            CharType => "`char`",
            Lifetimes => "lifetimes",
            Effect => "effects other than `io`",
            ReExports => "re-exports",
            DynTrait => "`dyn Trait`",
            AsyncAwait => "`async`/`await`",
            AssociatedItems => "associated types and constants",
            DropImpls => "user `Drop` impls",
            NonLoopLabels => "labels in a non-loop position",
        }
    }

    /// Whether this is one of the constructs that the 0.2 profile excludes (`E0230`–`E0249`).
    pub fn is_02_exclusion(self) -> bool {
        use Unsupported::*;
        match self {
            DynTrait | AsyncAwait | AssociatedItems | DropImpls | NonLoopLabels => true,
            Tuples | EnumPayloads | ResultType | Generics | Traits | Methods | Closures | ForLoops
            | LoopLoops | Break | Continue | LocalReferences | ElementBorrows | StoredReferences
            | HeapAllocation | StringValues | FloatingPoint | WideIntegers | PartialFn | TrustedFn
            | ExternFn | RawPointers | Macros | NestedModules | UnicodeIdentifiers | CharType
            | Lifetimes | Effect | ReExports => false,
        }
    }

    /// The diagnostic message: `not supported in 0.1: <feature>`, or
    /// `not supported in 0.2: <feature>` for a 0.2 exclusion.
    pub fn message(self) -> String {
        let profile = if self.is_02_exclusion() { "0.2" } else { "0.1" };
        format!("not supported in {profile}: {}", self.feature())
    }
}
