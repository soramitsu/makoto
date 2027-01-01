# Native backend: interface between the pieces

Status: experimental, for macOS and Linux on ARM64. Nothing here is part of
the qualified toolchain. The [bootstrap compiler](../src/compiler.mkt) and
its seed are unchanged and stay the reference for every comparison.

```
source --build--> Core --emit_c--> C11          compared byte for byte with the seed
                   |
                   +----lower----> Flow --arm64--> Mach-O or ELF object --linker--> executable
```

| Files | Piece |
| --- | --- |
| `core/` | Typed Core in Makoto: data model, builder from source, C emitter |
| `extent.mkt` | Sizes and offsets of every type, the one written layout |
| `arm64/` | Flow reader and validator, ARM64 encoder, Mach-O and ELF object writers |
| `runtime/` | The C runtime object, and its import list and linking for macOS |
| `linux/` | Import list, linking, verification and tests for Linux |
| `lower.mkt`, `main.mkt` | Core to Flow, and the program from source to Flow |
| `build.sh`, `check.sh`, `tests/` | Source to executable, and the comparison of both paths |
| `docs/design/2026-12-31-native-backend.md` | Stages and the proposed change to D-31 |

## Source subset

The input is a framed program as `toolchain/input.sh` writes it: the root
module, then `#file NAME` sections for its modules, then `#spec NAME` and
`#proof NAME` sections. One root file without a frame is the smallest case.

| Step | Adds |
| --- | --- |
| 1 | Functions over `bool`, `u8 u16 u32 u64 usize i8 i16 i32 i64` and `()` as a result: `let`, assignment and compound assignment, `if`, `while`, `return`, tail expressions, blocks, calls, literals, `as`, `as%`, arithmetic, bit operations, comparisons, short-circuit `&&` and `\|\|`, and `print_int print_uint print_bool print_str println` |
| 2, what `toolchain/src` uses | Modules and `mod::name` paths, `const`, companion files, `&[T]` and `&mut [T]` parameters, subslices, `.len()`, fixed local arrays, `Vec<u8>` with `vec_new vec_try_reserve vec_push vec_extend_from_slice`, `match read_byte()`, `print_bytes`, `eprint_bytes`, up to 16 source parameters, `requires`, `ensures`, `invariant` and function `decreases` |
| 3, what the native tools use as well | `struct`, `Option<T>` and `Vec<T>` in general, `#[derive(Copy)]` enums with payloads, `for`, `break`, `match`, `?`, `assert`, `&T` and `&mut T` parameters, struct and vector results, `vec_remove`, release of owned values on every path |

Anything else is refused with a diagnostic and a nonzero status. A refusal
is never replaced by a guess.

**The builder refuses whatever the seed refuses.** The seed accepts fewer
operators than chapter 01. Among others it refuses shifts and wrapping
operators on `i8` and `i16`, bit operations on signed types and on `bool`,
and `bool as u8`. The table in [core/README.md](core/README.md) has every
operator and type. It also lists what only the builder refuses, among it
programs that the seed compiles wrongly.

**Clauses.** A clause is never dropped silently. The seed checks clauses at
run time, and Core carries the ones it checks:

| Clause | When the seed checks it |
| --- | --- |
| Loop `invariant`, `decreases` | Always, before every test of the condition: invariants in order, then the measure |
| Function `requires` | On entry, wherever it is written |
| Function `decreases` | On entry, against the value of the call of the same function that is active |
| Function `ensures` | On return, if it is written inline or belongs to the root module's companion. Other companion `ensures` are not checked in an ordinary build, and the seed does not report that |
| `assert` | Where it stands |

The builder leaves out of Core exactly the companion `ensures` that the seed
does not check, and nothing else. A clause it cannot reproduce is refused.
The rule for total functions (a loop needs a measure) is not enforced.

**Loop measures.** A measure is an exact integer of any size. It is
evaluated before every test of the condition. From the second time on, the
program faults unless the previous value was not negative and the new one
is smaller. A checked cast inside the measure can also fault, the first
time included. The last value may be negative, because no round follows it.

`lower.mkt` keeps a measure as 64-bit words and a sign. The types and
literals in the measure fix the number of words, so nothing can overflow.
`n` takes one word, `a - b` one word and a sign, `a * b` of 64-bit values
two words. The first evaluation is in front of the loop and the second one
at the end of its body, so no flag for the first round is needed. Both the
check and the arithmetic use ordinary Flow instructions. A measure
that could need more than 1024 bits is refused.

**Function measures.** The seed keeps the measure of the active call in a
static pair: whether a call is active, and its measure as an unsigned
128-bit number. A nested call faults unless its measure is smaller. The
pair is restored on return. `lower.mkt` keeps the same pair in one Flow
global per function.

## Core

The model is [chapter 03](../../kotowari/03-core.md), sections 2 and 6.
Names of nodes and fields match the chapter. Each statement performs at
most one operation and carries its site and source span. **The C emitter
reads Core and the seed layout table, nothing else.** It does not consult
source text, except to copy bytes a node refers to by span.

[core/core.mkt](core/core.mkt) is the definition of the tables. The parts
that go beyond scalars:

| Part | Form |
| --- | --- |
| Types | Scalars have fixed numbers. `COMPOSITE + r` is row `r` of the interned table: `ARRAY(T, n)`, `SLICE(T)`, `VEC(T)`, `OPTION(T)`, `STRUCT(d)`, `ENUM(d)`. Equal types have equal numbers. `d` names a row of the definitions |
| Parameters | Type of the referent and a mode: `VALUE`, `REF` or `REF_MUT`. `&[T]` is `SLICE(T)` with `REF`. A `REF` or `REF_MUT` local denotes the referent |
| Places | A root local and projections: `FIELD(i)`, `INDEX(l)`, `RANGE(lo, hi)`. `INDEX` and `RANGE` name temporaries that a `BOUNDS` or `RANGE_CHECK` statement bound for exactly this place, and a `RANGE` is the last projection |
| Arguments | `BY_VALUE` an operand, `SHARED` a place, `MUT` a place. An array or vector place at a slice formal lends its elements |
| Reads | `LOAD(place)` for a Copy component, `LEN(place)`. A whole non-Copy local is read only by a `MOVE` operand |
| Construction | `NEW_STRUCT`, `NEW_ARRAY`, `REPEAT`, `NEW_SOME`, `NEW_NONE`, `NEW_VARIANT`. `vec_new()` is a call |
| Statements | `BOUNDS`, `RANGE_CHECK`, `SWITCH` with arms and payload locals, `DROP`, `ASSERT`, `BREAK`, `CONTINUE` |
| Clauses | `requires`, `ensures`, one `decreases` per function, `invariants` and one `decreases` per loop, as specification trees |

`x?` is a `SWITCH` whose `None` arm drops the live owned locals and returns
`None`. `for i in a..b` is a `WHILE` over a mutable local, without a measure:
its increment cannot overflow. `Option<T>` is an enum with the variants
`None` (0) and `Some` (1), in patterns as well.

**Ownership.** Vectors, and structs and options that contain one, are owned.
Core says explicitly where their storage is released: a `DROP` on every path
that leaves the scope of an initialized owned local, and before an
assignment that overwrites one. `lower.mkt` and the C emitter release
nothing else.

A constant is always bound by a `Let` of its own first. No other operand is
a constant, except the text of a string literal and the `()` of `Some(())`. `lower.mkt` relies on this and
stops with status 3 otherwise.

The *seed layout table* holds what the seed's text depends on and chapter
03 Core does not: the offset of the token after an expression (used in
temporary names), parenthesized values, compound assignment as written,
and the flags that select runtime text. The builder writes it. Only the C
emitter reads it. It is not part of Core, and neither the validator nor
`lower.mkt` may depend on it.

Acceptance: for every program in the corpus of `core/check.sh`,
`emit_c(build(source))` is byte-identical to the seed compiler's complete
output, and every program the seed refuses is refused. The corpus covers
each construct at each type, type limits, faults and refusals. It includes
the framed source of `toolchain/src` and of the native tools.

## Layout

[extent.mkt](extent.mkt) computes the size, alignment and offsets of every
type. It is the only place that knows them. The C text gets its layout from
the C compiler, so `check.sh` compiles assertions that the two agree, for
every type of every test program.

| Type | Bytes |
| --- | --- |
| `bool`, `u8` ... `u64`, `usize`, `i8` ... `i64` | Its width, little-endian, naturally aligned. `bool` is one byte, 0 or 1 |
| `&[T]`, `&mut [T]` | `data` at 0, `len` at 8. Size 16. `len` counts elements |
| `[T; n]` | `n` elements without gaps other than those of `T` |
| `Vec<T>` | `data` at 0, `len` at 8, `cap` at 16. Size 24. An empty vector that never held anything is all zero |
| Elements of a vector | `T` without gaps, as in an array. Other scalars than `u8` take eight bytes each, extended to 64 bits: the seed has one vector for them all, and lends no slice of the narrow ones |
| `Option<T>` | A byte, 0 for `None` and 1 for `Some`, then `T` at the next multiple of its alignment. `Option<()>` is two bytes. `Option<Vec<u8>>` has eight more bytes at the end, a host error of the seed that is always 0 here |
| `struct` | Fields in order, each naturally aligned. Alignment is the largest of the fields, and the size a multiple of it |
| `enum`, always `Copy` | 16 bytes, aligned to 16, as one unsigned 128-bit number: the variant's index plus 1 in the low byte, then the payload fields in order without gaps, then zeros |

`None` is all zero. Elements of a vector or array have a size that is a
multiple of their alignment. A slice, and an element, never has size zero.

## Flow 2

Flow is a typed control-flow graph over mutable virtual registers and
byte-addressed memory. It is ASCII, one item per line, single spaces between
fields, LF line ends, no blank lines, no comments and decimal numbers
without leading zeros. `-0` is not a number, and `end` is followed by one
line end and nothing else. Flow 2 replaces Flow 1, which is refused.

```
flow 2
data <k> <lowercase hex, or - when empty>
global <k> <size>
func <id> <name> <parameter count> <result type or void>
regs <type>...            (or: regs -)
slots <size>...           (or: slots -)
block <n>
<instruction>...
<terminator>
endfunc
entry <id>
end
```

`data`, `global`, `func` and `block` numbers are dense from 0 in order. All
`data` lines come first, then all `global` lines, then the functions.
Block 0 is the function's entry and is never a jump target. `name` matches
`[A-Za-z_][A-Za-z0-9_]*`, is for diagnostics and need not be unique. Register
`r` is written as its bare index. The first `<parameter count>` registers are
the parameters. Types are `bool u8 u16 u32 u64 i8 i16 i32 i64 ptr`. `usize`
is written `u64`.

A `global` is `size` bytes of writable memory, zero at the start of the
program. A slot is `size` bytes in the frame of the call, with undefined
contents. Both are aligned to 16 and at least 1 byte.

| Instruction | Meaning |
| --- | --- |
| `at n` | Position of the instructions after it in this block, a byte offset into the framed source |
| `const d v` | `v` is decimal, `-` allowed for signed types, `0` or `1` for `bool`, only `0` for `ptr` |
| `move d a` | same type |
| `add sub mul` `d a b` | checked at the operand type |
| `addw subw mulw` `d a b` | wrapping |
| `div rem` `d a b` | truncating. Zero divisor and `MIN / -1` fault |
| `and or xor` `d a b` | integers, or `bool` |
| `shl shr` `d a b` | checked: `b` is `u32` and below the width. For `shl`, a·2^b must be representable in the type. `shr` is arithmetic for signed types |
| `shlw` `d a b` | discards high bits, but still faults when `b` is not below the width |
| `neg d a` | checked, signed |
| `not d a` | bit complement, or logical not for `bool` |
| `eq ne lt le gt ge` `d a b` | `d` is `bool`. Order comparisons need integers. `eq` and `ne` also take `ptr` |
| `cast d a` | checked conversion between integer types, same type allowed. `a` may be a `bool`, which becomes 0 or 1. Nothing converts to `bool` |
| `castw d a` | the value modulo 2^M, read in the destination type, so `i8` to `u64` sign-extends |
| `addr d slot s k`, `addr d global g k`, `addr d data m k` | `d` is `ptr`: byte `k` of the item. `k` is at most its size |
| `offset d a k` | `ptr` plus `k` bytes, `k` below 2^31 |
| `index d a i k` | `ptr` `a` plus `i` times `k` bytes, `i` is `u64`, `k` is from 1 to 2^31 - 1. No check |
| `load d a k` | `d` from the bytes at `a` plus `k`, at the type of `d`. `k` below 2^31, any alignment |
| `store a k b` | register `b` to the bytes at `a` plus `k`, at the type of `b` |
| `zero a n`, `copy a b n` | clear `n` bytes, or copy them from `b` to `a`. The ranges are equal or disjoint. `n` is from 1 to 2^31 - 1 |
| `bounds i n` | `u64`. Fault unless `i < n` |
| `check c class` | `bool`. Fault with this class unless `c` |
| `call d f a...` | `d` is `-` exactly when `f` returns `void` |
| `rt d name a...` | a runtime function, see below. `d` is `-` when it has no result |
| `str k` | print data item `k` |

| Runtime function | Parameters and result |
| --- | --- |
| `print_int` `print_uint` `print_bool` `println` | `i64`, `u64`, `bool`, none |
| `print_bytes` `eprint_bytes` | `ptr`, `u64` length |
| `read_byte` | returns `i64`, the byte or -1 at the end |
| `realloc` | `ptr`, `u64`, returns `ptr`, 0 when it fails |
| `free` | `ptr`, which may be 0 |
| `memcpy` `memmove` | `ptr` to, `ptr` from, `u64` length. No result |

| Terminator | Meaning |
| --- | --- |
| `jump n` | |
| `branch c n m` | to `n` when `c` is true, otherwise `m` |
| `ret a` or `ret -` | `-` exactly when the result is `void` |
| `trap class` | fault |

Operator semantics are those of [chapter 01](../../kotowari/01-language.md),
section 6.1. If the seed compiler behaves differently, report it. Do not
choose silently. Flow admits every operator above at every type listed,
including those the seed refuses. Check those against section 6.1 with
expected values that do not come from this backend.

Operands are read before `d` is written, so `d` may equal an operand. A
block no path reaches is valid and counts as initialized. A `bool`
register is exactly 0 or 1, and so is a byte loaded as `bool`.

A register is used only where it is initialized on every path from block 0.
Memory has no such check. A load, store, `zero` or `copy` outside the
storage it was given an address of is an error of the producer, and no
reader can see it. The entry function has no parameters and returns `void`
or `u8`. A function has at most 64 parameters. A slice takes two of them and a struct result one.

**How values use Flow.** This is what `lower.mkt` does. The backend does not
depend on it.

| Value | Form |
| --- | --- |
| Scalar | A register. A call that borrows it gets the `ptr` to a slot with its value, and after an exclusive loan the register is loaded again |
| Slice | Two registers, `ptr` and `u64` length |
| Array, vector, struct, option, enum | A slot holding the layout above. A parameter or argument is a `ptr` to it, by value or by reference alike. Nothing writes the storage of a by-value argument during the call |
| Result that is not a scalar | The caller passes a `ptr` to its slot as the first parameter, and the function returns `void` |

**Faults.** Every fault behaves as the seed's `check(0)`: `Makoto runtime
check failed` and a newline go to standard error, then the process exits
with status 101, which flushes standard output. Effects before the fault
remain visible and effects after it do not happen. A failed write is a
fault. Compare the two streams separately.

Every fault also has a class and a source position. The backend passes both
to the runtime. The runtime ignores them, because the seed prints one
message for all faults. A test runtime prints them.

| Class | Number | Raised by |
| --- | --- | --- |
| `bounds` | 1 | `bounds`, an index or range check, `vec_push` without room |
| `overflow` | 2 | `add sub mul shl neg cast`, and `div rem` for `MIN / -1` |
| `div_zero` | 3 | `div`, `rem` |
| `shift` | 4 | `shl shr shlw` with a count that is not below the width |
| `unreachable` | 5 | `trap` |
| `variant` | 6 | reserved |
| `precondition` | 7 | `requires` |
| `postcondition` | 8 | `ensures` |
| `invariant` | 9 | `invariant` |
| `termination` | 10 | `decreases` |
| `assertion` | 11 | `assert` |

`check` and `trap` take any class. Numbers 1 to 5 are in the order of the
exit statuses in chapter 05, section 7.1. An instruction that can fault
needs an `at` before it in its block. Without one the program is refused, as
it is with a class name not in the table. The position of a check is the
start of the statement or clause it belongs to. Output functions and
allocation are outside this rule: a failed write has class 0 and position 0.

`println` follows the seed and does not flush. Chapter 01 says it should.
This is a known difference, left to the owner.

**Reserved.** 128-bit integers and indirect calls. A Flow 2 reader refuses
them.

## Machine code

Targets: `arm64-apple-macos`, and Linux on ARM64 with static musl. The text
below describes macOS, and the end of this section what Linux changes.
Nothing before this section depends on the target.

Function `id` is the local symbol `_mk_f<id>`,
following AAPCS64 with Apple's rules (`x18` is never touched, `x29`/`x30`
frame records are kept, the stack is 16-byte aligned). A register holding a
value of a narrow type is always zero-extended or sign-extended to 64 bits,
including arguments and results.

**Arguments.** The first eight go in `x0` to `x7`. Argument `i` from 8 on is
at `sp + 8 * (i - 8)` when the call is made, as a full extended 64-bit
value. Apple packs narrow stack arguments. This code does not, because only
functions of the same object have more than eight.

**Frames.** Every page of a frame is touched in order, from the caller's
side, before anything in it is used. So a stack that is too small stops at
its guard page. No call writes below an untouched page.

**Faults** leave the straight path: a conditional branch goes to code after
the function's last block, which loads the class and the position and calls
`_mk_fault`. A branch that cannot reach its target is a refusal.

**What the backend requires.** An instruction needs its `at` because of its
name, not its operands: a `cast` to a wider type needs one too, though it
cannot fault. The results of `read_byte` and `realloc` must have a
destination, so `rt -` is refused for them.

**Limits.** Beyond these a program is refused, with the limit in the
message:

| What | Limit |
| --- | --- |
| Parameters of a function, arguments of a call | 64 |
| One slot, one global, all globals together | below 2 GiB each |
| One frame, counted with 8 bytes for every register | below 2 GiB |
| A position | below 2^32 |
| Blocks of one function times its registers, in groups of 64 | 2^31 |
| Functions, data items and globals together | 16777202 |
| Machine code | below 2 GiB |
| The object | below 4 GiB |
| The Flow text | 512 MiB |

If the backend itself runs out of memory, that is an assertion fault of the
tool: status 101, the usual message, and no object.

The object exports `_mk_entry`. It imports `_mk_fault` always and each
runtime function that the program uses, in the order of the table above:
`_mk_print_int _mk_print_uint _mk_print_bool _mk_println _mk_print_bytes
_mk_eprint_bytes _mk_read_byte _realloc _free _memcpy _memmove`. `str` uses
`_mk_print_bytes`.

```c
uint32_t mk_entry(void);              /* exit status, 0 when the entry is void */
_Noreturn void mk_fault(uint32_t class, uint64_t position);
void mk_print_int(int64_t);
void mk_print_uint(uint64_t);
void mk_print_bool(uint64_t);         /* 0 or 1 */
void mk_println(void);
void mk_print_bytes(const uint8_t *, uint64_t);
void mk_eprint_bytes(const uint8_t *, uint64_t);
int64_t mk_read_byte(void);
```

**Linux.** `backend::translate` takes the target, `backend::MACOS` or
`backend::LINUX`. A program of the seed has no arguments, so each tool is
built for one target: `build.sh native-linux` and `arm64-linux`. The two
objects of a program hold the same constants, globals, symbols and
relocations, and the same code but for the probes.

| | macOS | Linux |
| --- | --- | --- |
| Object | Mach-O | ELF, `ET_REL`, with `.text .rela.text .rodata .bss .note.GNU-stack` and the tables of symbols and names |
| Names | `_mk_f0`, `_mk_entry`, `_realloc` | `mk_f0`, `mk_entry`, `realloc` |
| Relocations | `BRANCH26`, `PAGE21`, `PAGEOFF12` | `CALL26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, all with addend 0 |
| Pages that a frame touches | every 16 KiB | every 4 KiB, the smallest page that a kernel may have |
| Narrow arguments on the stack | in eight bytes, unlike Apple's rule | in eight bytes, which is the rule |

An ELF object has no limit of its own below 4 GiB for the file. The other
limits are the same.

## Runtime and linking

This section describes macOS. [Linux](#linux) follows at its end.

`runtime/` holds the C that stays: `main`, input and output, and the fault
exit. It is compiled once to one object, `runtime.o`. `main` runs `mk_entry`
on a thread with a stack of 256 MiB and a guard page, the size that the seed
uses for its entry when a program has wide arrays.

`runtime/imports.txt` lists the symbols that `runtime.o` may leave undefined,
one per line. The build fails if the object needs another one, and if a
program object needs one that neither `runtime.o` defines nor the list of
the previous section names.

The system linker makes the executable. A program object defines no external
symbol but `_mk_entry`, so it cannot replace a function that the runtime
calls. `runtime/sections.txt` lists the sections that it may have, with their
flags. `link.sh` refuses any other, so an object cannot bring code that runs
before `main`.

`main` waits for the thread with all signals blocked. So SIGPIPE and SIGXFSZ
end the program inside the write, as in the seed's ordinary entry.

```sh
sh runtime/build.sh OUTPUT.o [SOURCE.c]              # runtime.c by default
sh runtime/link.sh PROGRAM.o RUNTIME.o OUTPUT
sh runtime/verify.sh EXECUTABLE PROGRAM.o RUNTIME.o
```

`link.sh` links twice from the same inputs and refuses the result unless both
are identical. The executable names both objects by SHA-256 in the section
`__TEXT,__objects`. `verify.sh` checks an executable against its two objects
by linking them again and comparing every byte. A change to one byte of
code, one relocation or one import of the executable or of either object is
refused. The digests matter here: a changed relocation can link to the same
code, when the old and the new target lie in one page. They bind the
executable to the objects given to `verify.sh`, and do not show that those
objects are right.

The version of the SDK is in the load commands of the executable. After a
change of Xcode, `verify.sh` refuses older executables, and they have to be
linked again.

The scripts start again without the caller's variables and functions, except
`TMPDIR`. If somebody else controls the environment, start them with
`/bin/sh -p`: `SHELLOPTS=noexec` makes a plain `sh` return 0 without running
any script.

### Linux

```sh
sh linux/sysroot.sh zig LLVM LLD WORK SYSROOT        # tools and musl, or `debian SYSROOT`
sh linux/build.sh SYSROOT OUTPUT.o [SOURCE.c]
sh linux/link.sh SYSROOT PROGRAM.o RUNTIME.o OUTPUT
sh linux/verify.sh SYSROOT EXECUTABLE PROGRAM.o RUNTIME.o
```

The runtime is the same `runtime.c`. The rules for objects, the two links
and the comparison of every byte are those of macOS, with `linux/imports.txt`,
`linux/programs.txt` and `linux/sections.txt`. These points differ:

- Clang and LLD come from `SYSROOT`, with musl. The options are those of the
  recipe `cc-linux-arm64-musl/1`, plus `--strip-debug`.
- The section `.makoto.objects` holds the SHA-256 of both objects and of
  every library file that the linker gets.
- `link.sh` refuses an image that is not static or not at a fixed address,
  has a segment that can be written and executed, or a stack that can be
  executed. There is no signature.
- The guard of the thread's stack has 64 KiB, since musl does not probe.

## Acceptance

The rows are for macOS. `linux/check.sh` repeats them on Linux where it says
so below the table.

| Test | What must hold | Script |
| --- | --- | --- |
| Programs | The native executable and the one from the seed's C agree on standard output, standard error, exit status and every allocation and release, for each program that `main.mkt` accepts. Programs that allocate run again with the first allocations, one in the middle and the last one failing. The C written from Core is the seed's | `check.sh`, `tests/case.sh` |
| Generated programs | The same, for programs at three levels: scalars, then arrays, slices, vectors and up to 16 parameters, then structs, options, enums, `match`, `?` and `for`. Functions have `requires`, `ensures` and `decreases` at random, some of which fail. Programs that the seed refuses are left out, at most 5 % | `check.sh`, `tests/generate.mkt` |
| Generated owners | The same, for the paths on which owned values are released: options, matches, `?`, assignments, moves, loops, early returns and failed clauses. Native code may release what a match has bound earlier than the C does, at the end of the arm. Another order is accepted. Another set of releases is not | `check.sh`, `tests/owners.mkt` |
| Core programs | Each program of the core tests, and each operation on vectors, arrays, structs, options and enums at every type, either compiles or is refused with the message of the core compiler | `check.sh`, `tests/case.sh` |
| Refusals | One line that starts with `native: byte N:`, status 1 and no output | `check.sh`, `tests/refused.txt` |
| Loop measures | Loops with many forms of measure fault for the same arguments as the seed's C | `tests/measures.sh` |
| Layout | `extent.mkt` gives every type the size, alignment and offsets that it has in the seed's C. The C compiler judges | `tests/layout.sh` |
| Faults | The class, and the source position, of every kind of fault | `tests/classes.sh` |
| Stack | Endless recursion stops at the guard page with a signal and no output, with small frames, frames of many pages and arguments on the stack. Where it stops is outside the comparison with C | `tests/deep.sh` |
| The compiler | `toolchain/src`, built natively, writes the pinned snapshot, passes the suites of `toolchain/bootstrap.sh` and refuses what the C build refuses, with the same messages and status | `self.sh` |
| The native tools | Built through C, they compile their own source to an object. The tools made from that object write the same object, and the two executables are identical | `twice.sh` |
| Deliberate errors | Each error in `tests/mutations.txt` is noticed by the named program, and each one in `tests/broken.txt` keeps the native compiler from writing the snapshot | `tests/mutations.sh` |
| Linking | The same object and tools give the same executable twice. A changed byte of code, relocation or import is refused | `runtime/check.sh` |

`check.sh` runs the rows down to the stack, and the errors in
`tests/mutations.txt`. A difference between a native
program and the seed's C comes from the lowering or from the backend.
`tests/flowc.sh` translates the same Flow to C to tell which.

`linux/check.sh` runs these rows on Linux, with the same programs: programs,
generated programs and owners, core programs, faults, stack, the native
tools and linking. Of the row for the compiler it runs the snapshot, and it
compares the answers to all programs and refusals of `check.sh`. The suites
of `toolchain/bootstrap.sh` need a C compiler on the guest and do not run.
Refusals, loop measures and layout do not depend on the target. It has
errors of its own in `linux/tests/mutations.txt`.
