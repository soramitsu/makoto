# Lexer, parser and formatter

`makoto-fmt [--check] [--message-format human|json] [--package DIR]` formats a
package or the files that it is given. Its status is 0 when nothing had to
change, 1 after a diagnostic or a difference that `--check` found, and 2 for a
wrong call. Build and check it after
[bootstrapping](../README.md#start-without-rust).

```sh
sh toolchain/syntax/check.sh target/toolchain
```

The first argument is the directory with `makoto-seed`. `base`, `syntax` and
`driver` after it select parts. The check requires a stored case for every
code in [syn_codes.mkt](syn_codes.mkt).

The grammar is in [chapter 01](../../kotowari/01-language.md), and that of
specifications in [chapter 02](../../kotowari/02-specification.md). The
points below are decisions of [syn_parse.mkt](syn_parse.mkt) and
[syn_check.mkt](syn_check.mkt) where the grammar leaves a choice or where a
refusal may surprise. [trees.txt](cases/trees.txt) and
[refusals.txt](cases/refusals.txt) have an example of most of them.

## Expressions

- The condition of a proof `if` and the value of a proof `match` take no struct
  literal and no block without parentheses, like those in executable code.
- Type arguments after a value stand only directly before `(`. So `f::<u8>(x)`
  is a call, and `f::<u8>` alone and `Vec::<u8>::new()` are refused. They are
  also refused on the callee of an `example` and in the middle of a path.
- A constant type argument is an integer literal, a negated one or a block. A
  name in that place is a type.
- `t.0.1` selects twice. It is not a number after a point.
- A tuple type or value with one element is refused with `E0100`, a tuple
  pattern with `E0121`.
- `*e` is a prefix operator like `-` and `!`. A statement that starts with an
  `if`, a `match` or a block goes on through an infix operator, so
  `if c { .. } *p = v;` multiplies. The message of `E0119` says so. Put a `;`
  before the statement that starts with `*`.
- The body of a closure is executable code. A closure in a specification is
  `E0128`. It takes `requires`, `ensures` and `uses` but no `decreases`, and no
  comma after its last parameter. As the upper end of the range of a binder it
  needs parentheses.
- `.len()` is always the built-in operation. `.push`, `.update`, `.concat` and
  `.subrange` are methods in executable code and built in in specifications and
  in the arguments of a call that can be either.
- The fields of a struct literal are written `name: value`. There is no short
  form.
- In a pattern a bare name binds, except for the whole pattern of a `match`
  arm, where it is refused with `E0121`.

## Items and statements

- After a function type in a signature or a field, the clauses belong to the
  item. `fn f() -> fn(u8) -> u8 requires p {}` is a contract of `f`. Only a
  `type` alias gives a function type a contract of its own.
- Every condition has its own word, `ensures a ensures b`. A comma between two
  conditions is refused.
- `writes` is a word of the language only before `NAME [` in the clauses of a
  function, and `E0107` on another item.
- A label before a statement that is no loop is `E0234`. The statement itself
  is still parsed.
- The parser accepts a receiver on every function. The front end decides
  whether it stands in an `impl` or a trait.
- The members of a trait take no attributes and no `pub` (`E0118`). Associated
  types and constants are `E0232`, and an `impl` of `Drop` is `E0233`.
- `#[derive]` takes `Copy`, `Clone` and `Eq`, also over several attributes.
  Another name is `E0223`.
- An `example` and a trait may stand in `.mkt` and `.spec.mkt` files. A
  `.spec.mkt` has only inherent `impl` blocks. A `spec fn` without a body is
  possible only there (`E0151`), and a `const fn` keeps its body there.
- A path has at most two names, except `std::module::name`. A longer one is
  `E0224`.

[syn_profile.mkt](syn_profile.mkt) reports what the language version of the
package does not have. The parser accepts the grammar of 0.2 for both
versions. After an error it goes on at the next statement, member or item, so
one run shows the errors of a whole file.
