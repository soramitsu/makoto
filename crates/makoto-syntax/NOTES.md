# makoto-syntax — notes

Lexer, AST, parser and Misogi for Makoto 0.1 and the 0.2 services profile (ch. 01 §8).
Diagnostic codes `E0001`–`E0299` belong to this crate (catalogue with documentation:
`src/codes.rs`). Entries 1–24 are the 0.1 questions; entries 25 onwards are the 0.2 ones,
and where a 0.2 entry changes a 0.1 entry it says so.

## Spec questions

Each entry states the question and the reading implemented.

1. **`////` comments.** Ch. 01 §1 recognises `///` before `//`. Read literally, every line
   comment that starts with `///`, including `////…` separator lines, is a doc comment (Rust
   treats `////` as ordinary). Implemented literally.
2. **Unattached doc comments.** A `///` run that is not followed, across whitespace only, by an
   item (inside a body, before another comment, at the end of a file) has no attachment. The
   spec gives no rule; such comments are accepted as ordinary comments, without a diagnostic.
   Doc comments between an item's attributes and its keyword are attached to the item.
3. **Block-like statements and continuations.** Ch. 01 §2.3: only a *complete* `if`, `match`
   or block may omit `;`. Round-2 finding 36: parse an expression through its postfix and infix
   continuations. Implemented: a statement-position expression is parsed through
   continuations, so `if c { a } else { b } - 1;` is one expression statement (and a statement
   `-x;` or `[a, b];` directly after a `}` continues the expression). `;` may be omitted only
   when the outermost node is the `if`/`match`/block.
4. **Block arms.** A match-arm body that *begins* with `{` is exactly that block, with no
   infix or postfix continuation, so that "a comma may be omitted after a block arm" is
   unambiguous (`1 => { a } -1 => b` is two arms). An arm body that begins with `if` or
   `match` is an ordinary expression and needs a comma before another arm (the spec says
   "a block arm").
5. **`ghost let mut`.** The grammar admits `'ghost'? 'let' 'mut'?`; ch. 02 §1 rule 1 makes ghost
   variables immutable. Rejected (`E0116`), as is `let mut` in a proof block; `let mut` in a
   specification block is `E0125`.
6. **Line breaks inside string literals.** Accepted; they contribute their bytes ("source
   characters contribute their UTF-8 bytes"), so a CRLF inside a literal contributes two bytes.
   Misogi never changes string literals.
7. **Context-neutral arguments.** Every argument of a call in an executable context is parsed
   permissively: specification-only syntax (quantifiers, `==>`, `<==>`, comparison chains,
   `old`, sequence operations, `Seq::empty()`) is accepted anywhere inside it, and blocks in it
   are executable blocks. `result` is still rejected there (it is positional). The front end
   must reject the specification-only syntax when the formal is not `ghost`.
8. **Negative literals.** `-128i8` is `Unary(Neg, Int)`. The front end must treat unary minus
   applied directly (not through parentheses) to an integer literal as a negative literal that
   is range-checked with its sign (ch. 01 §3). Patterns carry the sign in `PatternKind::Int`.
9. **`result` placement.** Accepted only in `ensures` clauses of exec `fn` items, never inside
   `old` (`E0105`); lemma and axiom `ensures` have no result. Whether the function returns `()`
   is left to the front end.
10. **`self` placement.** Only in the `where` predicate of a type alias (`E0106`).
11. **Proof `if`/`match`.** The struct-literal restriction of ch. 01 §2.4 is also applied to the
    condition of a proof `if` and the scrutinee of a proof `match`: the grammar writes
    `SpecExpr`, but the `{` that follows has the same ambiguity.
12. **Specification `if` without `else`** is accepted syntactically; its value is `()` and the
    front end rejects it where a value is needed.
13. **Empty statements** (`;`) are not in the grammar and are rejected.
14. **Places.** An assignment target is a path followed by field selections and indexing;
    parentheses do not make a place (`(x) = 1;` is rejected). A borrow operand is a path
    followed by field selections; indexing in it is "not supported: borrowing of elements".
    Two-segment paths (`m::C = 1`) are accepted syntactically and left to resolution.
15. **`ghost` on spec-fn, lemma and axiom parameters** is accepted syntactically; the spec
    gives it no meaning there. The front end decides.
16. **File roles.** A body-less `fn` outside a `.spec.mkt` file is rejected (`E0151`).
    `example` items are accepted in `.mkt` files (ch. 02 §10.1 lists them for spec files but
    does not forbid them elsewhere). `mod` is accepted in any `.mkt` file; that only the root
    module declares modules is for the front end (the parser does not know which file is the
    root).
17. **Effects.** The parser rejects unknown effect names (`E0109`) and reports the future
    effects of ch. 01 §5.1 as "not supported in 0.1: effect `alloc`" (`E0228`).
18. **Attributes.** The parser checks names, arguments and the item kind; eligibility
    (`#[derive(Copy)]` field types, `#[test]` function shape) is for the front end.
19. **Constant expressions** (array lengths in types, `const` initializers) are parsed in
    executable mode.
20. **Casts in specifications.** The parser accepts both cast operators. The front end resolves
    aliases and checks that wrapping targets a plain machine integer (ch. 02 §2.1).
21. **Unsupported features.** One stable code per feature (`E0201`–`E0229`) with the message
    `not supported in 0.1: <feature>`. Not recognisable in a parser and so not emitted here:
    library packages, dependencies, mutual recursion, struct invariants, threads, build
    scripts. `pub use` is "re-exports" (ch. 01 §7); `pub` or attributes on `mod`/`example` are
    plain errors (`E0118`).
22. **`assert forall … by { … }`** is an ordinary `assert` whose operand is a `forall`
    quantifier and whose hint is a block; the front end recognises the form (and decides
    whether a parenthesised `(forall …)` is the same form).
23. **Implementation limit.** Nesting deeper than 64 levels (each operator of a chain counts
    one level) is refused with `E0129`, so that no input can exhaust the stack of the parser or
    of any later recursive pass. The spec has no limit; 64 is far beyond real programs.
24. **Misogi style** (the spec fixes only the properties): width 100, indentation 4; one
    clause per line under the signature, and the body's `{` on its own line after clauses;
    groups printed flat when they fit (so `if c { a } else { b }` stays on one line up to 100
    columns, where rustfmt would break at 50); vertical lists get trailing commas; items,
    fields, variants, arms and statements one per line, with at most one blank line kept where
    the source had one. A comment on the same line as the preceding token stays at the end of
    that output line (it may move past a `,`, `;` or `)` on the line); every other comment gets
    its own line. Closing type arguments print as `>>`.

## 0.2 services profile

25. **Profiles in one parser.** The parser accepts the 0.2 grammar (ch. 01 §8.2). A construct
    that 0.2 still excludes keeps its 0.1 code (`E0201`–`E0229`, ch. 05 §11.7) or takes a 0.2
    exclusion code (`E0230`–`E0234`) and the message `not supported in 0.2: <feature>`
    (`profile::refusal`; for a partly lifted feature it names the remaining part: `isize`,
    `impl Trait` types). `profile::constructs_beyond_0_1` lists, under their 0.1 codes and
    messages, the constructs of a parsed file that 0.1 did not have; the front end refuses such
    files at load until it checks 0.2.
26. **Turbofish.** §8.1 puts type arguments in expressions after `::` (`parse::<u64>(s)`); the
    grammar's `Path GArgs? '('` and `'.' Ident GArgs? '('` are read with that `::`. So `<` in an
    expression is always a comparison or shift. Paths keep at most two segments, so the type
    arguments of a call follow the whole path (`Vec::<u8>::new()` is not expressible; write
    the type on the binding). A turbofish must be followed by `(`.
27. **Generic arguments.** A constant argument is an integer literal, a negated one or a block
    (`Buf<{ N + 1 }>`); a name is a type. Trailing commas are allowed in generic parameter and
    argument lists, not in the parameter list of an `Fn(…)` bound (the grammar has none).
28. **Tuples** have two or more elements (§8.3), although the grammar's `'(' Type ',' … ')'`
    also admits `(A,)`; one-element tuple types, literals and patterns are refused (`E0100`,
    patterns `E0121`). `t.0` takes a canonical decimal index without suffix; the lexer does not
    read `0.1` after a `.` as a float, so `t.0.1` is two projections.
29. **Labels.** A `'name` is a label before `:` at the start of a statement (after `{`, `}`,
    `;`, the `]` of `#[unroll]`, or at the start of the file) or after `break`/`continue`;
    anywhere else it is a lifetime (`E0227`). A label before a statement that is not a loop is
    `E0234`, and the statement is parsed on its own.
30. **Closures.** In an executable or context-neutral position `|`, `||` and `move` start a
    closure. In the upper endpoint of a quantifier binder (`|i in lo..hi|`) a closure needs
    parentheses. A closure in a specification is `E0128`. An untyped closure's body is an
    executable expression (it inherits the struct-literal restriction of the position, so
    `while all(|x| x > 0) {}` works); `-> T` requires clauses and a block. Clause owners: a
    closure and a function type take `requires`, `ensures` (with `result`) and `uses`; no
    `decreases` (the grammar's `FnClause` admits it; a function value cannot be recursive by
    name). Closure parameters take no trailing comma.
31. **Contracted function types** exist only as the right-hand side of a `type` alias: after a
    function type in a signature or a field the clauses belong to the item (`fn f() -> fn(u8)
    -> u8 requires p {}` is a contract of `f`). The grammar's first alias form admits `where`
    after any type, a function type included; that is left to the front end.
32. **`partial`** is written before `fn` on items, trait and impl members and function types
    (`partial fn(u8) -> u8`); §8.2 lists it only for items.
33. **Receivers.** The grammar admits `self`, `&self` and `&mut self` on any `fn` item, and the
    parser follows it (0.1 entry 10 is extended: `self` is also legal in a function, spec
    function or lemma with a receiver); that a receiver belongs to a trait or impl member is
    the front end's rule. Spec functions and lemmas take generics and receivers (ch. 02 §11.1
    `spec fn view(self)`), axioms take generics only. In a trait or impl, a spec function or
    lemma may end in `;` (a declaration); elsewhere it needs its body.
34. **Members.** Trait members take neither attributes nor `pub` (`E0118`); impl members take
    both. Associated `type`/`const` members are `E0232`, `impl Drop for` is `E0233`.
35. **File roles** (ch. 02 §10.1 has no rule for the new items): a trait may be declared in an
    implementation or interface file, an impl only in an implementation file (`E0150`).
36. **Struct invariants** have no terminator: the predicate ends where the next item begins
    (no item keyword continues an expression). Misogi prints `} invariant |s| …` on the
    closing line of the struct.
37. **Patterns.** A bare name binds only inside a pattern or at the top of a `let`; at the top
    of a match arm, `if let` or `while let` it stays `E0121` (the grammar's `SubPat` adds the
    name, `Pattern` does not). Range patterns are inclusive with integer literal bounds (a sign
    is allowed, as for literal patterns); half-open ranges are `E0121`. `S { .. }` without
    fields is accepted. `Some(p)` takes any sub-pattern.
38. **Places** (0.1 entry 14 is replaced for borrows and extended for assignments): a path or
    `self`, then fields, tuple fields, indexing and `*`, with `(*p)` allowed as a base; a
    borrow operand may end in one subslice `[lo..hi]` (`Arg` of §8.2; also the sequence of a
    `for`). A subslice anywhere else is `E0114`.
39. **Strings.** A string literal is accepted as a whole call argument of any call and as the
    whole initializer of a `const` (§8.1); elsewhere it stays `E0216`. That includes the
    arguments and outcome of an `example`: they are specification expressions (`ExArg ::=
    SpecExpr`, ch. 02 §10.2), not call arguments, and §8.1 does not say what a string denotes
    in a specification (an open owner decision). `str` is a type name
    (`&str`); it remains a reserved word, so the std declaration `type str = [u8] where …`
    of §8.6 is not expressible in source (nor is the bare slice type `[u8]`); the compiler
    must provide `str`.
40. **Sequence operations in executable code.** In an executable position `.push`,
    `.update`, `.concat` and `.subrange` are method calls (of `Vec` and others); in
    specification and context-neutral positions they stay the built-ins. `.len()` is always
    the built-in. This changes the diagnostics of invalid 0.1 programs (`s.push(1)` in
    executable code was `E0600` from the front end; it is now `E0206` at load).
41. **Derive.** `#[derive(…)]` takes any of `Copy`, `Clone`, `Eq` on a struct or enum, also
    split over several attributes; any other name is a macro (`E0223`). `#[linear]` applies to
    structs.
42. **Not implemented.** The comma-separated `ensures a, b` in an example of ch. 02 §11.3 is not
    in the grammar. Struct-literal field shorthand (`S { a, b, ..*s }` in D-177) is not in the
    grammar either; fields are written `a: a`. `expect` for tests (Q-14) is an open question.
    Some type-argument forms are not in the grammar either:
    - on an `example` callee (`example f::<u8>(…)`; the grammar's `Example` takes a bare
      `Path`);
    - on a value without a call (`None::<u8>`; §8.2 gives `GArgs` only before `(`);
    - in mid-path (`VecDeque::<u8>::new()`, see entry 26).

    These are open owner decisions.
43. **Misogi** prints the new syntax in the 0.1 style: generic lists and argument lists break
    like other lists; a zero-parameter closure prints as `||`; a struct literal's `..base`
    and a pattern's `..` come last without a trailing comma; loops with clauses put the body's
    `{` on its own line.
44. **The payload operator `*e`** has no production in §8.2; §8.9 and §8.10 use it (`*b`,
    `*p = x`, `&mut *b`) and ch. 02 §11.3 writes `*self` in contracts. It is a prefix operator
    at the level of unary `-` and `!`, in every context. By ch. 01 §2.3 a statement-position
    `if`, `match` or block continues through an infix operator, so `if c { … } *p = v;` is a
    multiplication on the left of `=` (`E0119`, with a message that says so); the block-like
    statement needs its `;` before a statement that starts with `*`.
45. **Paths keep two segments** (the grammar's `Path` is unchanged and nested modules stay
    excluded, `E0224`), so the three-segment spellings in the prose of §8.6 and §8.12
    (`std::utf8::validate`, `std::task::spawn`) are not source text: a module of `std` is
    named like any other module (`task::spawn`). `Self::f(…)`, `T::f(…)` and `E::V { … }` are
    two-segment paths. This matches ch. 05 §11.4 (`std` is linked like a path dependency,
    whose modules are flat, §3.1) but not the prose `std::m::x` of ch. 01, 02 and 09; which
    one governs is an open owner decision.
46. **The forms of `std::intrinsics`** (ch. 04 §9.12, ch. 03 §6.2). The window clause
    `writes out[a .. b]` (H3) is a clause of a `fn` only (`E0107` elsewhere). `writes` is not
    a keyword: it starts a clause only when followed by a name and `[`. Misogi prints it
    like a subslice, `writes out[a..b]`. The term `written(out)` is an ordinary call. A
    `spec fn` without a body is an uninterpreted spec function (H4: "`F` is an uninterpreted
    spec function"). Like a contract declaration, it is legal only in a `.spec.mkt` file
    (`E0151` elsewhere); trait and impl members are unaffected. The spec allows both forms
    only in `std::intrinsics`. The parser cannot see which package a file belongs to, so
    the front end checks that.
47. **Built-in type names begin paths.** An integer type, `bool` or `Option` followed by
    `::name` is the first segment of a two-segment path (`u64::cmp`, `Option::map`,
    `u8::default()`), in expressions and as an `example` callee. `std` implements its traits
    for these types (§8.5), and every public function needs examples per impl (ch. 05
    §11.2), which can only name them this way. `u64::MIN` and `u64::MAX` stay the integer
    bounds. A built-in type name alone is still not an expression.

## Requests

None: nothing in `makoto-base`, `makoto-core` or the spec needs to change for this crate.
