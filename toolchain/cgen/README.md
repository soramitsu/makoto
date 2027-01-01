# C and Metal back ends

`core-emit-c` prints the C11 translation of a checked Core program, and a
second program prints Metal. The forms and options are at the head of
[main.mkt](main.mkt) and [metal.mkt](metal.mkt). Build and check them after
[bootstrapping](../README.md#start-without-rust).

```sh
sh toolchain/cgen/check.sh target/toolchain/makoto-seed
```

The head of [check.sh](check.sh) names its parts. The fixed C sources that a
program can include are in
[crates/makoto-cgen/src](../../crates/makoto-cgen/src).

[Chapter 05](../../kotowari/05-toolchain.md) has the rules for both kinds of
build, the recipes of the C compiler and the rules for parallel maps. This page
says when the back end replaces a piece of Core by something faster. A piece
that does not fit keeps its own translation, so none of this is an error that
a user sees. The interpreter always runs the Core as it is written.

## Fixed subscripts

[cg_const.mkt](cg_const.mkt) omits the bounds check of an array of fixed length
when the largest possible subscript is below the length. It follows immutable
`usize` copies, `&` with a constant, `%` by a constant other than zero, and a
sum of two bounded values that cannot overflow. A slice and a subscript of
unknown or mutable origin keep the check. A literal outside the array still
faults at its place in a checked build.

## Integer masks

[cg_mask.mkt](cg_mask.mkt) looks at straight-line `&`, `|`, `^` and `!` on
integers of one width and keeps the exact truth table of up to six inputs. With
it a release build reuses equal results, folds constants and finds shorter
forms, such as the bitwise selection of one of two words. Another statement, a
seventh input or 32 values end the group. [window.mkt](window.mkt) checks the
replacements exhaustively.

`--tune portable|arm64|metal` chooses between forms and needs `--release`. The
portable choice is made only for fewer operations. The other two also take an
equally long form with a shorter chain of dependent operations.

## Loops

[cg_plan.mkt](cg_plan.mkt), [cg_group.mkt](cg_group.mkt) and
[cg_range.mkt](cg_range.mkt) handle these forms. Each has a guard for the whole
range before the first write. The loop of the source runs when the guard fails,
so a fault comes at the same place after the same writes. Programs of version 0.2
get only some of them, see chapter 05.

- A copy, a fill, or a map whose elements do not depend on each other. An input
  may be the destination itself or has to be disjoint from it. A copy between
  ranges that overlap becomes one move of memory only if the order of the
  source reads each element before it is overwritten.
- On ARM64, a map of 64-bit elements with at most 64 steps and at least four
  multiplications that depend on each other handles several elements at once.
- A search through bytes compares 16 bytes and then groups of 64. The loop of
  the source finds the exact place inside a group with a hit.
- A copy of bytes directly before the CRC-64/XZ of the same bytes becomes one
  pass over them.

[cg_route.mkt](cg_route.mkt) also holds back a copy while slices of the
destination go through helper functions to a checksum. An operation that could
see the bytes writes them first, and so does a fault or an early return. When a
length before the copied bytes grows and moves them to the right, only the
bytes before them move, and the copy goes to the final place.

[cg_reuse.mkt](cg_reuse.mkt) keeps the answer of a function that only reads
bytes and returns a `bool`, as long as the bytes cannot change. The key has
every other argument too. The first call runs at its place in the source.

## Known algorithms

[cg_known.mkt](cg_known.mkt), [cg_sha.mkt](cg_sha.mkt) and
[cg_crc.mkt](cg_crc.mkt) recognize the SHA-256 block function, three UTF-8
decoders, CRC-16/IBM-3740 and the CRC-64/XZ loop. The loop is recognized by what
one step of it computes. The others are recognized by the SHA-256 of their
executable Core with all callees and without names, positions and contracts.
Renaming or moving a function keeps the match. Another constant, operation,
branch, check or callee ends it. A function that clears its registers keeps its
own code.

| Algorithm | ARM64 | x86-64 | Other |
| --- | --- | --- | --- |
| CRC-64/XZ | 16 lanes with PMULL | 8 lanes with PCLMUL | tables, four lanes |
| CRC-16/IBM-3740, from 64 bytes | 16 bytes a step with PMULL | 16 bytes a step with PCLMUL | tables, four bytes |
| UTF-8, with Clang | vectors | vectors | the loops of the source |

`--kernels` with `--library-json --release` adds the texts `arm64` (four SHA-256
chains) and `metal` (two lanes) as `sha256_kernels`. Both are null for a program
without a SHA-256 block function on words. Who uses them has to test for the
processor features first.

## What is proved and what is trusted

[NativeLoops.lean](../../formal/lean/Makoto/NativeLoops.lean) proves the
arithmetic of the guards, the order of copies and the reuse of answers.
[Crc64.lean](../../formal/lean/Makoto/Crc64.lean) and
[Crc64Fold.lean](../../formal/lean/Makoto/Crc64Fold.lean) prove the lanes of the
checksum, and [Utf8.lean](../../formal/lean/Makoto/Utf8.lean) and
[Utf8Pairs.lean](../../formal/lean/Makoto/Utf8Pairs.lean) those of the decoder.
The recognition itself, the memory accesses of the C text and the C compiler
are trusted.
