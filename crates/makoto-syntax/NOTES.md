# makoto-syntax — notes

Lexer, AST, parser and Misogi for Makoto 0.1. Diagnostic codes `E0001`–`E0299` belong to
this crate (catalogue with documentation: `src/codes.rs`).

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

## Requests

None: nothing in `makoto-base`, `makoto-core` or the spec needs to change for this crate.
