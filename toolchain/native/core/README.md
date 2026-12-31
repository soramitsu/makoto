# Typed Core for the scalar subset

This directory translates Makoto to typed Core and prints Core as C11, in
the bytes of the seed compiler. The subset and the rules between the
pieces are in the [contract](../CONTRACT.md). The nodes are those of
[chapter 03](../../../kotowari/03-core.md).

| File | Contents |
| --- | --- |
| [core.mkt](core.mkt) | The data model: tables, accessors and constructors |
| [wellformed.mkt](wellformed.mkt) | The checker of Core. It imports only `core` |
| [scope.mkt](scope.mkt), [typing.mkt](typing.mkt), [build.mkt](build.mkt) | Source to Core |
| [layout.mkt](layout.mkt) | The seed layout table |
| [cemit.mkt](cemit.mkt) | Core and layout to C |
| [main.mkt](main.mkt) | Source on standard input, C on standard output |
| [build.sh](build.sh), [check.sh](check.sh) | Build with a seed, and test against it |

```sh
sh build.sh SEED OUT                   # OUT/main < program.mkt > program.c
sh check.sh SEED [OUT]                 # corpus, refusals, mutations, generated programs
FIRST=1000 GENERATED=2000 sh check.sh SEED
```

A refusal exits with 1, prints `core: byte N: reason` and writes no C.
Status 2 means that the source could not be read or exceeds 16 MiB.
Status 3 means that the checker rejected what the builder made, and 4 that
the layout table does not fit Core. Neither has a known cause.

## Reading Core

A pass that consumes Core needs `core.mkt`, `wellformed.mkt` and the
source bytes. It must not read the layout.

```
let mut c = core::empty();
let mut y = layout::blank();
let mut b = scope::open_scope(&source);
if !build::program(&mut c, &mut y, &mut b, &source) { ... b.at, b.why ... }
if wellformed::check(&c, source.len()) != 0 { ... }
```

`Core` is eight vectors of words with fixed-width records. Use the
accessors, not the field positions. Every reference is a `usize` index and
`core::NONE` is an absent one. Function, statement, block, operand and
specification indices are global. **Local indices belong to one
function**, so `local_type(c, f, l)` takes both.

**Functions.** `0 .. INTRINSICS` are `PRINT_INT`, `PRINT_UINT`,
`PRINT_BOOL`, `PRINT_STR` and `PRINTLN`, without a body. Source functions
follow in source order, up to `func_count`. `c.entry` is `main`.
`func_ret` is `UNIT`, `BOOL` or an integer type. `func_public`,
`func_partial` and `func_io` record `pub`, `partial` and `uses io`.

**Locals.** `0 .. param_count` are the parameters. Types are `BOOL` and
the nine integer types, never `UNIT`. `usize` stays distinct from `u64`.
A source local has the span of its identifier, `local_mutable`, and
`local_shadow`, the number of earlier bindings of that name in the
function. A temporary has the span of its expression, is immutable, and
`is_temp` is true. Use the index to name a local. Spans are not unique:
the result of a conditional and a parenthesized operand can start alike.

**Blocks** are linked lists: `block_first(c, b)`, then `next(c, x)` until
`NONE`. Scopes of the source are not blocks. `{ ... }` and shadowing leave
no trace, because locals already differ.

**Statements** have a `kind`, a dense preorder `site` within the function
and a span `first .. limit`. A statement does at most one operation, and
its operands were evaluated by earlier statements, so following the list
gives the evaluation order.

| Kind | Fields |
| --- | --- |
| `LET` | `dst`, `rvalue`: `USE` (`lhs`), `UNARY` (`op`, `lhs`), `BINARY` (`op`, `lhs`, `rhs`), `CAST` (`to`, `wrapping`, `lhs`) |
| `ASSIGN` | `dst`, a mutable source local, and `src` |
| `CALL` | `callee`, `arg_count`, `arg(c, x, i)`, `dst`. `dst` is `NONE` for a unit callee, otherwise a fresh temporary, even if the source discards it |
| `IF` | `cond`, `then_block`, `else_block`, which may be empty |
| `WHILE` | `head`, `cond`, `body`, `measure` |
| `RETURN` | `value`, or `NONE` in a unit function |

- `lhs`, `rhs`, `src`, `cond`, `value` and `arg` give operand indices.
  `operand_kind` is `COPY` (`operand_local`), `CONST_BOOL`
  (`operand_value`), `CONST_INT` (`operand_value`, `operand_int`) or
  `CONST_BYTES`. `operand_type` gives the type of the first three.
- `operand_value` is modulo 2^64. A negative `i8` constant has the high
  bits set, and `core::negative` tells it from a large unsigned one.
- The operand of `PRINT_STR` is `CONST_BYTES`, a span of the source from
  the opening to after the closing quote. Decode it with
  `lex::literal_next` and `lex::literal_byte`, starting one byte after
  `operand_first`. It can contain zero bytes and can be empty.
- `op` alone does not say whether an operation is signed. Take the type
  from the operand: `core::signed(core::operand_type(c, f, lhs))`.
  Comparisons have a `BOOL` destination, so there the operand is the only
  source. A shift count is always `U32`.
- A cast reads its source type from the operand and its target from `to`.
- A minus sign directly before a number is part of the constant, not a
  `NEG`.
- `&&`, `||` and conditional expressions are `IF`s. Both arms end in a
  `LET` with the same `dst`, except an arm that returns. This is the only
  case in which two statements bind one local. A temporary is never
  assigned.
- `x += e` is `LET t = USE x`, the statements of `e`, `LET u = t + e` and
  `ASSIGN x = u`. The old value is read first.
- The statements of a loop's head run before every test, the last one
  included.
- Every path ends in a `RETURN`. The builder adds the one that a unit
  function may omit. No statement follows one that cannot complete.

**Loop measures.** `measure` is a specification expression of type `INT`
or `NONE` if the loop has no `decreases`. It is evaluated before the head
in every round, must not be negative when another round follows, and must
be smaller than in the round before. Its nodes are `SPEC_LOCAL`, `SPEC_INT`,
`SPEC_LIFT` (machine to mathematical), `SPEC_BINARY` (`ADD`, `SUB`, `MUL`
without overflow) and `SPEC_CAST` (checked).

## The checker

`wellformed::check` returns 0 or the first fault, for any contents of the
tables. It covers table and index bounds, spans within the function,
operand and result types, constant ranges, signatures of calls and
intrinsics, `effects(callee) ⊆ effects(caller)`, assignment only to
initialized mutable source locals, reading only what every path has bound,
one binding for each local on every path, dense preorder sites, blocks used
once, no unreachable statement, an explicit return on every path, measures
and the entry function. It accepts operators that the seed lacks, as
chapter 03 does. It cannot check `local_shadow` or literal text, which
need the source.

## The layout table

The C text depends on facts that Core does not hold, and the builder
writes these to `layout.mkt`: the names of temporaries, which contain the
offset of the token *after* the expression; copies made by parentheses;
the C type of a literal written before its type was known; which `IF` came
from `&&`, `||`, a value or an initializer; compound assignment; braces of
source scopes; and whether the runtime needs mathematical integers.

The runtime text itself comes from `emit.mkt`, except for one library that
the seed translates from Makoto on every run. `build.sh` copies that text
from the seed's output for an empty program. The old expression and
statement translators are not part of the program, so they cannot
contribute to the C of a function.

## What the seed accepts

`check.sh` tests every entry at every type: the accepted ones with the
`*.in` programs and the others with [table.txt](tests/table.txt). The
builder refuses what the seed refuses.

| Construct | `bool` | unsigned | `i8` `i16` | `i32` `i64` |
| --- | --- | --- | --- | --- |
| `+ - * / %` | | yes | yes | yes |
| `+% -% *%`, `<< <<% >>` | | yes | | yes |
| `& \| ^` | | yes | | |
| `== !=` | yes | yes | yes | yes |
| `< <= > >=` | | yes | yes | yes |
| `-a` | | | yes | yes |
| `!a` | yes | yes | | |
| `as`, `as%` to and from any integer type | | yes | yes | yes |
| `+= -= *= /= %= <<= >>=` | | yes | | yes |
| `&= \|= ^=` | | yes | | |
| `+%= -%= *%= <<%=` | | | | |
| conditional expression, conditional initializer | yes | yes | | yes |
| conditional as the value of a function or `return` | yes | yes | yes | yes |
| shadowing, `let _ = a`, call as a statement | yes | yes | | yes |
| an immutable `let` hiding an outer `let mut` | | yes | | |
| loop measure `a` | | yes | | |
| loop measure `a + b`, `a - b`, `a * b` | | yes | yes | yes |

A parameter cannot be shadowed. `let u: () = g();` is refused, `return
g();` and a trailing `g()` in a unit function are accepted. A conditional
operand at the end of a trailing value or inside an argument needs
parentheses. `let _ =` takes no conditional whose arms hold statements.

## What only this builder refuses

[stricter.txt](tests/stricter.txt) holds examples. `check.sh` confirms that
the seed still accepts them. [limits.sh](tests/limits.sh) covers the limit on
declarations.

| Refused | Reason |
| --- | --- |
| A unit value without a semicolon in an `if` or `while` body that is not the end of the function | The seed returns from the function there |
| A conditional initializer or assignment in which every arm returns | The seed reads an uninitialized variable. The specification calls the rest unreachable |
| `1 << k` without a type | The seed makes it `u32`, the specification `i32` |
| An unsuffixed literal above the range of `i32` under a cast | The seed reads it as `u64`, the specification refuses it |
| Measures with division, negation, conditionals, `as%` or a cast of a sum | Not reproduced |
| More than 60 unannotated declarations that depend on each other | The seed gives up at 128 steps, of which one declaration can take two |
| Names that select host functions in the seed (`os_read`, `task_park`, `Mutex`, ...), also for variables | They add parts to the runtime text |
| Contracts, attributes, constants, modules, `for`, `match`, arrays, records and other features outside the subset | Outside stage 1 |
