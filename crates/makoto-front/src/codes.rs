//! Stable diagnostic codes of the front end (`kotowari/05-toolchain.md` §10).
//!
//! `makoto-front` owns the range `E0300`–`E0899` of the front-end letter `E` (the syntax crate
//! owns `E0001`–`E0299`, the Core validator `E0900`–`E0919`). Every diagnostic of this crate is
//! an error. A code is never reused for a different meaning.
//!
//! * `E0300`–`E0329`: package and module structure (ch. 01 §7, ch. 02 §10.1);
//! * `E0330`–`E0369`: names, imports, visibility, sealed-interface reference rules;
//! * `E0370`–`E0399`: contract declarations and their implementations (ch. 02 §10.1 rule 1);
//! * `E0400`–`E0469`: types and type formation (ch. 01 §3);
//! * `E0470`–`E0499`: constants (ch. 01 §3.2, ch. 02 §7);
//! * `E0500`–`E0599`: typing of expressions, patterns and statements;
//! * `E0600`–`E0649`: modes: the exec/spec/ghost/proof boundary, `old`, `result` (ch. 02 §1–§2);
//! * `E0650`–`E0699`: Shimenawa: initialization, moves, loans, writes (ch. 01 §3.1, §4);
//! * `E0700`–`E0729`: effects and capabilities (ch. 01 §5.1–§5.2);
//! * `E0730`–`E0769`: totality, control flow and unreachable code (ch. 01 §5.3, §6.3);
//! * `E0770`–`E0799`: attributes, `main`, tests and examples (ch. 01 §6.5, §7, ch. 02 §10.2);
//! * `E0800`–`E0819`: constructs outside the 0.1 profile detected by the front end, reported as
//!   `not supported in 0.1: <feature>` (ch. 06 §1);
//! * `E0890`: internal compiler error (the lowered Core failed validation).

// ---------------------------------------------------------------------------------------------
// Package and module structure
// ---------------------------------------------------------------------------------------------

/// A source file (`.mkt`) that is not directly in `src/`.
pub const MISPLACED_SOURCE: &str = "E0300";
/// Two inputs with the same path.
pub const DUPLICATE_FILE: &str = "E0301";
/// The package has no `src/main.mkt` (0.1 builds binary packages only).
pub const NO_ROOT_MODULE: &str = "E0302";
/// A source file whose module name is not an identifier (or is a reserved word).
pub const BAD_MODULE_NAME: &str = "E0303";
/// `mod name;` outside the root module's `src/main.mkt`.
pub const MOD_OUTSIDE_ROOT: &str = "E0304";
/// `mod name;` naming a module whose `src/name.mkt` is not among the package sources.
pub const MISSING_MODULE_FILE: &str = "E0305";
/// A `.mkt`, `.spec.mkt` or `.proof.mkt` file that belongs to no declared module.
pub const ORPHAN_FILE: &str = "E0306";
/// A module declared twice, or `mod main;`.
pub const DUPLICATE_MODULE: &str = "E0307";
/// The module dependency graph has a cycle (ch. 01 §7).
pub const MODULE_CYCLE: &str = "E0308";

// ---------------------------------------------------------------------------------------------
// Names, imports, visibility
// ---------------------------------------------------------------------------------------------

/// A name that resolves to nothing in scope.
pub const UNKNOWN_NAME: &str = "E0330";
/// Two definitions or imports of one name in a module namespace (all files of a module share
/// one namespace), or a definition that collides with a built-in name.
pub const DUPLICATE_DEFINITION: &str = "E0331";
/// A reference to a private item of another module.
pub const PRIVATE_ITEM: &str = "E0332";
/// A reference to a struct field that is private to another module (in a projection, an
/// assignment or a struct literal).
pub const PRIVATE_FIELD: &str = "E0333";
/// `use m::x;` where `m` is not a module of the package or `x` not an item of it.
pub const BAD_IMPORT: &str = "E0334";
/// A spec file refers to an item that is not defined in a spec file (ch. 02 §10.1 rule 2).
pub const SPEC_FILE_REFERENCE: &str = "E0335";
/// A name that resolves to an item of the wrong kind for its position (a function used as a
/// value, a type used as a function, …).
pub const WRONG_KIND: &str = "E0336";
/// A path prefix that names both a module and an enum in scope.
pub const AMBIGUOUS_PATH: &str = "E0337";
/// An unknown enum variant or struct field name.
pub const UNKNOWN_MEMBER: &str = "E0338";
/// Duplicate fields in a struct, variants in an enum, parameters in a signature, or fields in
/// a struct literal.
pub const DUPLICATE_MEMBER: &str = "E0339";

// ---------------------------------------------------------------------------------------------
// Contract declarations (ch. 02 §10.1)
// ---------------------------------------------------------------------------------------------

/// A contract declaration in `m.spec.mkt` without a body in `m.mkt`.
pub const DECL_WITHOUT_BODY: &str = "E0370";
/// The implementation differs from its contract declaration in visibility, name, parameter
/// names, order, modes or types, or result type.
pub const DECL_MISMATCH: &str = "E0371";
/// An implementation of a contract declaration states clauses of its own.
pub const IMPL_HAS_CLAUSES: &str = "E0372";

// ---------------------------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------------------------

/// A name in type position that is not a type.
pub const NOT_A_TYPE: &str = "E0400";
/// A type that is not allowed in its position: a specification-only type (`int`, `nat`,
/// `Seq`) in executable code, `()` or `Option` as a field or element, a non-scalar array
/// element, `Option` payload or refinement base, …
pub const BAD_TYPE_POSITION: &str = "E0401";
/// A cycle through type aliases, struct fields by value, constants, array lengths or
/// refinement predicates.
pub const TYPE_CYCLE: &str = "E0402";
/// An array length that is not a constant `usize` in `0..=65535`.
pub const BAD_ARRAY_LENGTH: &str = "E0403";
/// `#[derive(Copy)]` on a struct with a field that is not Copy.
pub const BAD_DERIVE_COPY: &str = "E0404";
/// A refinement predicate that is not a quantifier-free, call-free specification expression of
/// type `bool` over `self` and constants.
pub const BAD_REFINEMENT: &str = "E0405";

// ---------------------------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------------------------

/// A construct outside the closed constant fragment (a call, a local variable, a block with
/// statements, …) in a constant expression.
pub const NOT_CONSTANT: &str = "E0470";
/// A constant expression applies an operator outside its domain (overflow, division by zero,
/// shift amount, out-of-range cast, out-of-bounds index, `unreachable`).
pub const CONST_DOMAIN: &str = "E0471";
/// A refinement predicate met during constant evaluation is false (or cannot be decided).
pub const CONST_REFINEMENT: &str = "E0472";

// ---------------------------------------------------------------------------------------------
// Typing
// ---------------------------------------------------------------------------------------------

/// The expression's type differs from the expected one (no implicit conversion applies).
pub const TYPE_MISMATCH: &str = "E0500";
/// An integer literal outside the range of its type.
pub const LITERAL_RANGE: &str = "E0501";
/// `None`, `[]` or `Seq::empty()` (or an untyped literal) where no type can be inferred.
pub const CANNOT_INFER: &str = "E0502";
/// An operator applied to operands of unsuitable types.
pub const BAD_OPERANDS: &str = "E0503";
/// A call with the wrong number of arguments, or an argument of the wrong passing mode
/// (a borrow where a value is expected, a missing borrow for a reference parameter, `&` for
/// `&mut` …).
pub const BAD_ARGUMENTS: &str = "E0504";
/// Field access on a non-struct, indexing of a non-array, `len()` of a non-array, …
pub const BAD_PROJECTION: &str = "E0505";
/// A struct literal that misses or repeats a field, or names an unknown one.
pub const BAD_STRUCT_LITERAL: &str = "E0506";
/// A pattern that does not fit the scrutinee, a duplicate or unreachable arm, a wildcard that
/// is not last.
pub const BAD_PATTERN: &str = "E0507";
/// A `match` that is not exhaustive over the scrutinee's base type.
pub const NON_EXHAUSTIVE: &str = "E0508";
/// A cast that is not integer-to-integer (or `as int` of a non-integer in a specification).
pub const BAD_CAST: &str = "E0509";
/// A statement-position `if`, `match` or block without `;` whose value is not `()`, or an `if`
/// without `else` used as a value.
pub const UNIT_EXPECTED: &str = "E0510";
/// Assignment to something that is not a writable place: an immutable binding, a by-value
/// or shared-reference parameter, a whole slice (ch. 01 §4.3 rule 7, §4.4).
pub const NOT_WRITABLE: &str = "E0511";
/// Equality on a non-Copy type in executable code.
pub const EQ_NOT_COPY: &str = "E0513";

// ---------------------------------------------------------------------------------------------
// Modes (ch. 02 §1–§2)
// ---------------------------------------------------------------------------------------------

/// A specification-only construct, type or value (ghost local, spec function, quantifier,
/// `old`, sequence operation, …) in executable code; or executable syntax that has no meaning
/// in a specification.
pub const SPEC_IN_EXEC: &str = "E0600";
/// An executable function called from specification or proof code.
pub const EXEC_IN_SPEC: &str = "E0601";
/// A lemma or axiom called outside proof code, or a proof construct where it is not allowed.
pub const LEMMA_OUTSIDE_PROOF: &str = "E0602";
/// `old` where it is not allowed (`requires`, measures of functions, spec functions, lemmas,
/// refinement predicates, constants, examples), or a non-parameter local inside `old`.
pub const BAD_OLD: &str = "E0603";
/// `result` in an `ensures` clause of a function that returns `()`.
pub const BAD_RESULT: &str = "E0604";
/// A specification `if` without `else` used as a value.
pub const SPEC_IF_WITHOUT_ELSE: &str = "E0605";
/// A specification block that is not `{ (let x = e;)* e }`.
pub const BAD_SPEC_BLOCK: &str = "E0606";
/// A wrapping specification cast without a machine integer target (ch. 02 §2.1).
pub const SPEC_MACHINE_CAST: &str = "E0607";
/// A local mentioned in a closed specification (an example argument or outcome, a refinement
/// predicate). Defensive: such contexts have no locals in scope, so resolution already fails.
pub const NOT_CLOSED: &str = "E0608";

// ---------------------------------------------------------------------------------------------
// Shimenawa (ch. 01 §3.1, §4)
// ---------------------------------------------------------------------------------------------

/// Use of a local that is not definitely initialized (it was moved on some path).
pub const USE_AFTER_MOVE: &str = "E0650";
/// A move out of a field, an element or a reference parameter.
pub const MOVE_OUT_OF_PLACE: &str = "E0651";
/// Conflicting accesses to one root within one argument list (ch. 01 §4.3 rule 4), a local
/// mentioned by a ghost argument counting as a shared borrow of its root.
pub const LOAN_CONFLICT: &str = "E0652";
/// `&mut p` of a place that is not writable, or `&mut` forwarding of a shared reference.
pub const BORROW_NOT_WRITABLE: &str = "E0653";
/// A borrowed place whose type does not fit the parameter's referent type (ch. 01 §4.3
/// rule 6).
pub const LOAN_TYPE: &str = "E0654";
/// A call taking a `&mut` argument that is not an expression statement or the entire
/// right-hand side of a `let` or assignment (ch. 01 §6.3).
pub const MUT_CALL_POSITION: &str = "E0655";
/// A borrow of something that is not a borrowable place.
pub const NOT_BORROWABLE: &str = "E0656";
/// A loop invariant or measure mentions a local that is not definitely initialized at the
/// pre-head state (ch. 02 §3.1).
pub const CLAUSE_UNINIT: &str = "E0657";

// ---------------------------------------------------------------------------------------------
// Effects and capabilities (ch. 01 §5)
// ---------------------------------------------------------------------------------------------

/// A call whose callee's effects are not contained in the caller's declared effects.
pub const EFFECT_NOT_DECLARED: &str = "E0700";
/// A package-defined function whose declared effects exceed the granted capabilities
/// (Komainu).
pub const CAPABILITY_DENIED: &str = "E0701";

// ---------------------------------------------------------------------------------------------
// Totality and control flow (ch. 01 §5.3, §6.3)
// ---------------------------------------------------------------------------------------------

/// A `while` loop without `decreases`.
pub const LOOP_WITHOUT_DECREASES: &str = "E0730";
/// A self-recursive function, lemma or spec function without `decreases`.
pub const RECURSION_WITHOUT_DECREASES: &str = "E0732";
/// `decreases` on a function, lemma or spec function that does not call itself.
pub const DECREASES_WITHOUT_RECURSION: &str = "E0733";
/// A self-call of a recursive spec function in the arguments of another self-call, in its
/// measure or in a `requires` clause; or a quantifier in a `requires` clause of a recursive
/// spec function (ch. 02 §3.3).
pub const BAD_SPEC_RECURSION: &str = "E0734";
/// Unreachable code: a statement or expression that no path can reach (ch. 01 §6.3).
pub const UNREACHABLE_CODE: &str = "E0735";
/// A function with a non-unit result has a path that ends without a value.
pub const MISSING_RETURN: &str = "E0736";

// ---------------------------------------------------------------------------------------------
// Attributes, main, tests, examples
// ---------------------------------------------------------------------------------------------

/// The root module has no `fn main`, or `main` has the wrong shape (ch. 01 §6.5).
pub const BAD_MAIN: &str = "E0770";
/// A `#[test]` function that takes parameters, returns a value or has `requires`.
pub const BAD_TEST: &str = "E0771";
/// An `example` whose callee is not an executable function, with the wrong number of
/// arguments, a misplaced or missing `before => after`, or a missing or forbidden outcome
/// (ch. 02 §10.2).
pub const BAD_EXAMPLE: &str = "E0772";
/// A recursive function marked `#[inline(always)]`.
pub const RECURSIVE_INLINE: &str = "E0773";

// ---------------------------------------------------------------------------------------------
// Outside the 0.1 profile
// ---------------------------------------------------------------------------------------------

/// `not supported in 0.1: library packages` (`src/lib.mkt`).
pub const UNSUPPORTED_LIBRARY: &str = "E0800";
/// `not supported in 0.1: mutual recursion`: a call cycle through more than one function,
/// lemma or spec function (direct self-recursion is allowed with `decreases`).
pub const UNSUPPORTED_MUTUAL_RECURSION: &str = "E0801";

// ---------------------------------------------------------------------------------------------
// Internal
// ---------------------------------------------------------------------------------------------

/// Internal compiler error: the lowered Core failed `makoto_validate::validate`. The message
/// carries the validator's message. Never a property of the user's program.
pub const INTERNAL: &str = "E0890";
