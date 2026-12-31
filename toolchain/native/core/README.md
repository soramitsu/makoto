# Typed Core

This directory translates Makoto to typed Core and prints Core as C11, in
the bytes of the seed compiler. The subset and the rules between the
pieces are in the [contract](../CONTRACT.md). The nodes are those of
[chapter 03](../../../kotowari/03-core.md).

| File | Contents |
| --- | --- |
| [core.mkt](core.mkt) | The data model: tables, accessors and constructors |
| [wellformed.mkt](wellformed.mkt) | The checker of Core. It imports only `core` |
| [scope.mkt](scope.mkt) | Tokens, brackets, visible names, reasons for a refusal |
| [items.mkt](items.mkt), [typing.mkt](typing.mkt) | Declarations, and the types of expressions |
| [value.mkt](value.mkt), [clause.mkt](clause.mkt), [build.mkt](build.mkt) | Expressions, clauses and statements to Core |
| [layout.mkt](layout.mkt) | The seed layout table |
| [ctext.mkt](ctext.mkt), [cdecl.mkt](cdecl.mkt), [cemit.mkt](cemit.mkt) | Core and layout to C: names, declarations, functions |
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
source bytes. It must not read the layout. It does not need the three
modules that write C.

```
let mut c = core::empty();
let mut y = layout::blank();
let mut b = scope::open_scope(&source);
if !build::program(&mut c, &mut y, &mut b, &source) { ... b.at, b.why ... }
if wellformed::check(&c, source.len()) != 0 { ... }
```

`Core` is seventeen vectors of words with fixed-width records. Use the
accessors, not the field positions. Every reference is a `usize` index and
`core::NONE` is an absent one. All indices are global, except that **local
indices belong to one function**: `local_type(c, f, l)` takes both.

**Types** are numbers, and equal types have equal numbers. `UNIT`, `BOOL`
and the nine integer types are constants. `usize` stays distinct from
`u64`. The others are interned: `shape` is `ARRAY`, `SLICE`, `VEC`,
`OPTION`, `STRUCT` or `ENUM`, and `0` for a scalar. `element`,
`array_length` and `definition` take them apart. `owned` tells whether a
value has storage that a `DROP` releases.

**Definitions** of structs and enums have a name, `def_copy` and members. A
member of a struct is a field with `field_type`. One of an enum is a
variant with `payload_count` types. A definition refers only to earlier
types. An enum with payloads is always `Copy`.

**Functions.** `0 .. INTRINSICS` are the thirteen functions without a body,
from `PRINT_INT` to `VEC_REMOVE`. The five on vectors have no parameter
records, since their types depend on the vector. Source functions follow
in source order, up to `func_count`. `c.entry` is `main`. `func_public`,
`func_partial` and `func_io` record `pub`, `partial` and `uses io`. Core
does not record `uses alloc`.

**Locals.** `0 .. param_count` are the parameters. `param_mode` is `VALUE`,
`REF` or `REF_MUT`, and the type of the local is that of the value referred
to. A source local has the span of its identifier, `local_mutable`, and
`local_shadow`, the number of earlier bindings of that name in the
function. A temporary has the span of its expression, is immutable, and
`is_temp` is true. Use the index to name a local. Spans are not unique.

**Places.** A place is a `root` local and `step_count` projections:
`FIELD` (`step_a` is the field), `INDEX` (`step_a` is a checked local) and
`RANGE` (`step_a` and `step_b` are checked locals). `RANGE` is the last one
and occurs only in arguments. `place_type` gives the type.

**Blocks** are linked lists: `block_first(c, b)`, then `next(c, x)` until
`NONE`. Scopes of the source are not blocks. `{ ... }` and shadowing leave
no trace, because locals already differ.

**Statements** have a `kind`, a dense preorder `site` within the function
and a span `first .. limit`. A statement does at most one operation, and
its operands were evaluated by earlier statements, so following the list
gives the evaluation order.

| Kind | Fields |
| --- | --- |
| `LET` | `dst` and `rvalue`, see below |
| `ASSIGN` | `dst` with `NONE` as `place`, or `place`, and `src` |
| `CALL` | `callee`, `arg_count`, `arg`, `arg_mode`, `dst`. `dst` is `NONE` for a unit callee, otherwise a fresh local, even if the source discards it |
| `IF` | `cond`, `then_block`, `else_block`, which may be empty |
| `WHILE` | `head`, `cond`, `body`, `measure`, `invariants_first`, `invariants_count` |
| `RETURN` | `value`, or `NONE` in a unit function |
| `BOUNDS` | `index`, `place`, `dst`: `index < len(place)`, and `dst` is the checked index |
| `RANGE_CHECK` | `low`, `high`, `place`, `dst`, `high_dst`: `low <= high <= len(place)` |
| `SWITCH` | `scrutinee`, `arms_first`, `arms_count` |
| `DROP` | `place`, whose storage it releases |
| `ASSERT` | `claim`, a specification expression |
| `BREAK`, `CONTINUE` | `depth`, the number of enclosing loops to skip |

| `rvalue` | Fields |
| --- | --- |
| `USE` | `lhs` |
| `UNARY`, `BINARY` | `op`, `lhs`, `rhs` |
| `CAST` | `to`, `wrapping`, `lhs` |
| `LOAD`, `LEN` | `place` |
| `NEW_STRUCT`, `NEW_ARRAY` | `arg(c, x, i)`, an operand for each field in the order of the declaration, or for each element |
| `REPEAT` | `lhs`, for every element of the array |
| `NEW_SOME`, `NEW_NONE` | `lhs` for the first |
| `NEW_VARIANT` | `variant` and `arg(c, x, i)` |

- `lhs`, `rhs`, `src`, `cond`, `value`, `scrutinee`, `index`, `low` and
  `high` give operand indices. `operand_kind` is `COPY` or `MOVE`
  (`operand_local`), `CONST_BOOL` (`operand_value`), `CONST_INT`
  (`operand_value`, `operand_int`), `CONST_UNIT` or `CONST_BYTES`.
- An argument of a call is an operand if `arg_mode` is `BY_VALUE`, and a
  place if it is `SHARED` or `MUT`. The lengths and indices in the place
  were checked by earlier statements.
- A `LET` binds every constant first, so constants occur only in a `USE`.
  The exceptions are literal text, passed by value, and `Some(())`.
- `operand_value` is modulo 2^64. A negative `i8` constant has the high
  bits set, and `core::negative` tells it from a large unsigned one.
- `CONST_BYTES` is a span of the source from the opening to after the
  closing quote. Decode it with `lex::literal_next` and
  `lex::literal_byte`, starting one byte after the quote. The span of a
  byte string starts at the `b`.
- `op` alone does not say whether an operation is signed. Take the type
  from the operand. A shift count is always `U32`.
- A minus sign directly before a number is part of the constant, not a
  `NEG`.
- `&&`, `||` and conditional expressions are `IF`s. All arms that complete
  end in a `LET` with the same `dst`. A `match` used as a value does the
  same. Only so can two statements bind one local.
- `x += e` reads the old value first, then runs `e`. An index in `x` is
  checked before that. If a call in `e` may change the vector, a second
  `BOUNDS` follows it.
- The statements of a loop's head run before every test, the last one
  included. The head has no `BREAK`, `CONTINUE` or `RETURN`.
- `for i in a..b` is a `WHILE` without a measure. A hidden mutable local
  counts, `i` is bound from it at the start of the body, and `ADD_WRAP`
  adds one before each `CONTINUE` of the loop and at the end.
- Every path ends in a `RETURN`. The builder adds the one that a unit
  function may omit. No statement follows one that cannot complete.

**Switches.** An arm has a `pattern`, its `pattern_value`, the locals that
it binds and a block. `PAT_VARIANT` numbers the variants from 0. `None` is
0 and `Some` is 1. Integers and `bool` use `PAT_INT` and `PAT_BOOL`, and
`PAT_ANY` is the last arm if it is there. `x?` is a `SWITCH` whose arm for
`None` releases the live locals and returns `None`.

**Ownership.** A local with storage is read as a whole only by `MOVE`, and
is then uninitialized. A `DROP` stands on every path that leaves the scope
of an initialized one, and before an assignment that overwrites it. The
value is computed before the `DROP`. A `match` on the name of an option
with storage moves it to a temporary. The arm that binds the value drops
it at its end. The seed's C releases it later, at the end of the scope of
the option.

**Clauses.** `requires_first` and `requires_count` give rows of clauses, and
so do `ensures_*` and `invariants_*`. A row has a `clause_spec`, a
`clause_origin` (`INLINE` or `COMPANION`) and a span. Core contains the
clauses that the seed checks at run time, and no others. `measure` and
`func_measure` have the type `INT`, or are `NONE`. The measure of a loop is
evaluated after the invariants and before the head in every round. It must
not be negative when another round follows, and must be smaller than in the
round before.

**Specification expressions** are trees. `spec_kind` is `SPEC_LOCAL`,
`SPEC_INT`, `SPEC_LIFT` (machine to mathematical), `SPEC_BINARY`,
`SPEC_CAST`, `SPEC_BOOL`, `SPEC_NOT`, `SPEC_NEG`, `SPEC_LEN`, `SPEC_INDEX`,
`SPEC_FIELD` or `SPEC_RESULT`. `ADD`, `SUB` and `MUL` have no overflow.
`AND` and `OR` evaluate the right side only if they need it. The builder
does not make the other kinds that `core.mkt` declares.

## The checker

`wellformed::check` returns 0 or the first fault, for any contents of the
tables. It covers:

- table and index bounds, spans within the function, blocks used once,
  dense preorder sites
- types, definitions, places, operands, results and the ranges of constants
- signatures of calls and intrinsics, and `effects(callee) ⊆
  effects(caller)` for `io`
- reading only what every path has bound, one binding of each local on
  every path, assignment only to mutable source locals and references
- an index or range in a place that was checked for exactly the place
  before it. A call or assignment that may change the vector ends the
  check, and so do a loop and the end of the block
- loans: a mutable one of a mutable place only, and none that overlaps
  another argument of the same call
- moves and drops: no value lost, released twice or used after a move.
  Every local with storage is uninitialized at a `RETURN`
- arms that cover the type once, with the bindings of the variant
- `BREAK` and `CONTINUE` inside enough loops, and one state of the locals
  where paths meet
- clauses, measures, the entry function, no unreachable statement and an
  explicit return on every path

It accepts operators that the seed lacks, as chapter 03 does. It cannot
check `local_shadow` or literal text, which need the source, nor `uses
alloc`, which Core does not record.

## The layout table

The C text depends on facts that Core does not hold, and the builder
writes these to `layout.mkt`. Only the emitter reads it. A consumer of Core
can ignore it.

| Table | Row for | Contents |
| --- | --- | --- |
| `names` | each local | The offsets in the name of a temporary, of which the second is that of the token *after* the expression. The C type of a literal written before its type was known. The copies that parentheses make |
| `terms` | each specification expression | The same |
| `groups` | each copy | Its name and the next copy |
| `forms` | each statement | How C writes it: which `IF` came from `&&`, `||`, a value or an initializer, compound assignment, `?`, `for`, silent and joined statements |
| `marks` | a place in a block | Text without a statement: braces of source scopes, declarations before a conditional, temporaries for references, a release that Core has as a move, the parts of an array or struct |
| `loans`, `passes` | each argument | The temporary for a reference |
| `frames` | each function | Whether C has a wrapper that checks clauses |

The emitter compares each fact with Core where it can, and answers with
status 4 if they do not fit.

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

[sweep.txt](tests/sweep.txt) has a line for each operation on vectors,
arrays, structs, options, enums and constants. `check.sh` tries each at
every scalar type, and the builder and the seed must agree. The seed is
irregular there. Some examples:

- `Vec<bool>`, `Vec<u32>` and `Vec<i64>` cannot be lent as slices or
  extended from one. A struct cannot have a field of the type `i8`, `i16`,
  `()` or `Option` of a struct without `Copy`.
- Only vectors, arrays, and structs can be lent from a field, not scalars.
- A `let` of a `Vec<u8>` or `Vec<u64>` needs no `uses alloc`, others do.
- In a `let` without a type, a literal beside an arm that returns needs a
  suffix, as in `if a > 3 { 5u64 } else { return 6; }`. Older seeds took it
  without one.
- A module cannot refer to one that refers back to it.

## What only this builder refuses

[stricter.txt](tests/stricter.txt) holds examples, and
[sweep.txt](tests/sweep.txt) names the types at which an operation is one.
`check.sh` confirms that the seed still accepts them.
[limits.sh](tests/limits.sh) covers the limit on declarations.

| Refused | Reason |
| --- | --- |
| A unit value without a semicolon in an `if` or `while` body that is not the end of the function | The seed returns from the function there |
| A conditional initializer or assignment in which every arm returns | The seed reads an uninitialized variable. The specification calls the rest unreachable |
| `1 << k` without a type | The seed makes it `u32`, the specification `i32` |
| An unsuffixed literal above the range of `i32` under a cast | The seed reads it as `u64`, the specification refuses it |
| Clauses with division, conditionals, `==>`, `as%`, a cast of a sum, a function, `old` of a field or a changed scalar, or two `bool` operands, and `decreases` on a field | Not reproduced |
| An `ensures` about the contents of a `&mut` parameter, or about a field of a struct result | Not reproduced. The seed checks the values at the return |
| More than 60 unannotated declarations that depend on each other | The seed gives up at 128 steps, of which one declaration can take two |
| Names that select host functions in the seed (`os_read`, `task_park`, `Mutex`, ...), also for variables | They add parts to the runtime text |
| A struct without `Copy` as a parameter by value | Outside the subset |
| `v = w;` and `p.v = w;` with a vector `w`, `Some(vec_new())`, `return Some(v)` of the owned struct that a match binds | Outside the subset. The value has to come from a call, or the name has to be returned |
| Vectors, slices and arrays of structs or of vectors, an array as a result, `Vec<u32>` in a struct | Outside the subset |
| A local that is a slice, as in `let s = b"abc";` | Core has slices only as parameters |
| `==` on structs, enums and options, `?` inside an expression, `match` as the new value of a struct with storage | Outside the subset |
| A pattern or a struct that shadows a local | Not reproduced |
| `u128`, `i128`, `&str`, `Result`, `slice_swap`, `#[linear]`, `#[test]` and the other parts of the language outside the contract | Outside the subset |
