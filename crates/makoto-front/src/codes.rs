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
//!
//! [0.2] Sub-ranges of the 0.2 services profile (ch. 05 §11.7), within the areas above. Every
//! constant of these ranges is marked `[0.2]`; a 0.1 front end issues none of them.
//!
//! * `E0410`–`E0449`: generics, traits, impls, coherence, instantiation;
//! * `E0520`–`E0559`: patterns, payload enums, tuples, methods, closures, `?`, function-type
//!   coercion;
//! * `E0660`–`E0679`: path-disjoint loans, in-place bindings, linear values, drops, closure
//!   captures;
//! * `E0702`–`E0715`: lock body effects, spawn of a borrowing closure, intrinsic effects;
//! * `E0737`–`E0745`: `loop`/`break`/`continue`, partial calls, cycles through function values;
//! * `E0820`–`E0849`: 0.2 exclusions found by the front end, reported as
//!   `not supported in 0.2: <feature>`.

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
/// A forbidden call or quantifier in a refinement predicate (ch. 02 §6, §11.4).
pub const BAD_REFINEMENT: &str = "E0405";

// ---------------------------------------------------------------------------------------------
// [0.2] Generics, traits, impls, coherence, instantiation (ch. 01 §8)
// ---------------------------------------------------------------------------------------------

/// [0.2] A method call or path that names no method of the traits in scope, or names methods
/// of more than one.
pub const UNKNOWN_TRAIT_METHOD: &str = "E0410";
/// [0.2] A type argument that does not satisfy a bound of its type parameter (`T: Ord` with no
/// `impl Ord` for the argument).
pub const UNSATISFIED_BOUND: &str = "E0411";
/// [0.2] Two impls of one trait that may apply to the same type (coherence).
pub const CONFLICTING_IMPLS: &str = "E0412";
/// [0.2] An impl that is in neither the trait's package nor the implementing type's package
/// (orphan rule).
pub const ORPHAN_IMPL: &str = "E0413";
/// [0.2] A blanket impl over a bare type parameter (`impl<T> Trait for T`).
pub const BLANKET_IMPL: &str = "E0414";
/// [0.2] An impl that omits a trait method without a default body.
pub const MISSING_TRAIT_METHOD: &str = "E0415";
/// [0.2] An impl method whose signature (parameters, modes, result, effects or `partial`)
/// differs from the trait's declaration.
pub const IMPL_SIGNATURE_MISMATCH: &str = "E0416";
/// [0.2] The type arguments of a generic call or constructor cannot be inferred and are not
/// written.
pub const CANNOT_INFER_TYPE_ARGUMENTS: &str = "E0417";
/// [0.2] A path with the wrong number of type or const arguments.
pub const WRONG_TYPE_ARGUMENT_COUNT: &str = "E0418";
/// [0.2] Polymorphic recursion (`f<T>` calling `f<Vec<T>>`), or a chain of instantiations
/// deeper than 64 (ch. 01 §8, fixture S2-26).
pub const INSTANTIATION_LIMIT: &str = "E0419";
/// [0.2] An impl that omits the body of a trait `spec fn` without a default body.
pub const MISSING_TRAIT_SPEC_FN: &str = "E0430";
/// [0.2] An impl that omits the proof of a trait lemma (a law), for example `le_trans` of
/// `Ord` (ch. 09 §4, package 3).
pub const MISSING_TRAIT_LEMMA_PROOF: &str = "E0431";
/// [0.2] A recursive type whose recursion does not go through `Box` or `Vec`.
pub const UNBOXED_RECURSIVE_TYPE: &str = "E0432";
/// [0.2] `Atomic<T>` where `T` is not an integer type or a refinement of one.
pub const NON_INTEGER_ATOMIC: &str = "E0433";
/// [0.2] A `[runtime]` table where the package may not have one: in a library, in a package
/// with neither `thread` nor a host effect, or `workers` or `task_stack_kib` without `thread`
/// (ch. 05 §11.1). The front-end side of `O0921`.
pub const BAD_RUNTIME_TABLE: &str = "E0434";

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
// [0.2] Patterns, payload enums, tuples, methods, closures, `?`, coercion (ch. 01 §8)
// ---------------------------------------------------------------------------------------------

/// [0.2] A `match` over 0.2 patterns (payload variants, tuples, bindings, nested patterns)
/// that does not cover every value. The 0.1 form keeps `E0508`.
pub const NON_EXHAUSTIVE_PATTERNS: &str = "E0520";
/// [0.2] A pattern that no value can reach because earlier arms cover it.
pub const UNREACHABLE_PATTERN: &str = "E0521";
/// [0.2] A pattern whose shape does not fit the scrutinee's type.
pub const PATTERN_TYPE_MISMATCH: &str = "E0522";
/// [0.2] `?` in a function whose return type is not `Result` or `Option` compatible with the
/// operand.
pub const BAD_TRY_RETURN: &str = "E0523";
/// [0.2] `?` on a `Result<_, E>` in a function returning `Result<_, F>` with no
/// `impl From<E> for F`.
pub const NO_FROM_FOR_TRY: &str = "E0524";
/// [0.2] A method call whose method is found neither inherent nor in a trait in scope.
pub const METHOD_NOT_FOUND: &str = "E0525";
/// [0.2] A coercion of a function or closure to a function type whose signature or effects
/// differ.
pub const FN_COERCION_MISMATCH: &str = "E0526";
/// [0.2] A call-scoped closure (one that captures a loan) used outside an argument position.
pub const ESCAPING_SCOPED_CLOSURE: &str = "E0527";
/// [0.2] A tuple index `.k` with `k` not less than the tuple's arity.
pub const TUPLE_INDEX_RANGE: &str = "E0528";
/// [0.2] A `let … else` whose `else` block can complete normally.
pub const LET_ELSE_COMPLETES: &str = "E0529";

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

/// [0.2] Two loans in one call whose paths overlap, at least one exclusive (path-disjointness,
/// ch. 03 §6.2; fixture S2-12).
pub const PATH_LOAN_CONFLICT: &str = "E0660";
/// [0.2] A move out of an in-place binding, a borrowed place, or a payload behind a loan
/// (fixture S2-1).
pub const MOVE_OUT_OF_BORROW: &str = "E0661";
/// [0.2] A write or an exclusive loan through `Shared<T>` (fixture S2-21).
pub const WRITE_THROUGH_SHARED: &str = "E0662";
/// [0.2] A subslice `p[a..b]` of a place that is not an array, slice or `Vec`.
pub const NOT_SLICEABLE: &str = "E0663";
/// [0.2] A drop of a value that is still lent. An internal consistency check of drop
/// elaboration.
pub const DROP_WHILE_LENT: &str = "E0664";
/// [0.2] A linear value that is not consumed on some path (fixture S2-25).
pub const LINEAR_NOT_CONSUMED: &str = "E0665";
/// [0.2] A linear element type in a collection or position that requires affine elements.
pub const LINEAR_ELEMENT: &str = "E0666";
/// [0.2] A mutable component of a refined value is lent without a postcondition
/// specifying the component's final value (ch. 02 §11.4).
pub const COMPONENT_POSTCONDITION: &str = "E0667";
/// [0.2] A use of an element, subslice or payload that was checked before a later effect of
/// the program may have removed it, as when the right side of `v[i] = e` replaces `v`
/// (ch. 01 §6.2).
pub const CHECK_LAPSED: &str = "E0668";

// ---------------------------------------------------------------------------------------------
// Effects and capabilities (ch. 01 §5)
// ---------------------------------------------------------------------------------------------

/// A call whose callee's effects are not contained in the caller's declared effects.
pub const EFFECT_NOT_DECLARED: &str = "E0700";
/// A package-defined function whose declared effects exceed the granted capabilities
/// (Komainu).
pub const CAPABILITY_DENIED: &str = "E0701";

/// [0.2] A lock callee with an effect outside `alloc`, or a partial lock callee: a lock body
/// may not sleep, do I/O, spawn, join or take another lock (ch. 01 §8.12, fixture S2-13).
pub const LOCK_BODY_EFFECT: &str = "E0702";
/// [0.2] `spawn` of a closure that captures a borrow (ch. 01 §8.12, fixture S2-14).
pub const SPAWN_CAPTURES_BORROW: &str = "E0703";
/// [0.2] A `uses` clause that names a 0.2 effect which the function's callee chain lacks
/// (plan §1.4).
pub const UNUSED_EFFECT: &str = "E0704";
/// [0.2] An allocation error could be returned even when every reservation succeeds.
pub const UNJUSTIFIED_ALLOC_ERROR: &str = "E0705";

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

/// [0.2] A `loop` without `decreases` in a total function (fixture S2-15).
pub const LOOP_KEYWORD_WITHOUT_DECREASES: &str = "E0737";
/// [0.2] A total function that calls a partial function, or coerces one to a function type
/// whose functions are total (ch. 01 §8, fixture S2-15).
pub const PARTIAL_CALL_IN_TOTAL: &str = "E0738";
/// [0.2] `break` or `continue` outside a loop, or naming an unknown label.
pub const BAD_BREAK_TARGET: &str = "E0739";
/// [0.2] A call cycle through function values or closures (fixture S2-19). Reported before
/// the validator's `E0910` would see the defunctionalised form.
pub const FN_VALUE_CYCLE: &str = "E0740";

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

/// [0.2] `not supported in 0.2: effectful C export`: a function exported to C with an effect
/// other than `io` and `alloc` (ch. 05 §11.9; the back-end side is `C0722`).
pub const UNSUPPORTED_EFFECTFUL_EXPORT: &str = "E0820";
/// [0.2] `not supported in 0.2: generic C export`: a generic function exported to C; a
/// monomorphic public wrapper is exported instead (ch. 05 §11.9).
pub const UNSUPPORTED_GENERIC_EXPORT: &str = "E0821";
/// [0.2] `not supported in 0.2: scoped borrowing task`: a task that borrows from its
/// spawner's frame (scoped threads).
pub const UNSUPPORTED_SCOPED_TASK: &str = "E0822";
/// [0.2] `not supported in 0.2: mutable static`: `static mut` and other mutable globals.
pub const UNSUPPORTED_MUTABLE_STATIC: &str = "E0823";

// ---------------------------------------------------------------------------------------------
// Internal
// ---------------------------------------------------------------------------------------------

/// Internal compiler error: the lowered Core failed `makoto_validate::validate`. The message
/// carries the validator's message. Never a property of the user's program.
pub const INTERNAL: &str = "E0890";
