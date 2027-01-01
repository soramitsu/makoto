# C back end integration

The compiler replays the source proofs before emitting either C mode. The emitter
also validates Core before translation. `Mode::Release` uses those proofs to erase
runtime checks and schedule eligible loops. Native code is
generated at S0. The verifier regenerates the C and selects its own local
`Recipe`. Record its ID, digest and tool identities, the generated-C digest
and the returned artifact digest and size.
Use `Artifact.path` to read the atomically published executable.

## Spec questions

- Chapter 05 §10 gives human display positions in lines and Unicode-scalar columns.
  Core supplies package-relative paths and half-open byte offsets. The checked
  executable reports these exact spans as `path:lo..hi`, or `<generated>` for a
  synthetic span. A client with source bytes can resolve line and column.
- An entry returning `u8` can produce every process status. Checked faults use
  separate statuses 101 (bounds), 102 (overflow), 103 (div_zero), 104 (shift)
  and 105 (unreachable). The obligation ID and span on stderr distinguish a
  fault from a normal return with the same status.
- Chapter 05 §7.1 requires defined C when an erased check would have failed.
  Release index bindings reduce the index modulo the length, using a divisor
  of one for an empty sequence. An empty slice borrows a live, aligned scratch
  element for the call. Direct projections into an empty array use a scratch
  element as well. This leaves every in-domain subscript unchanged and allows
  both loads and stores to use the saved subscript without a second check.
  Release `Unreachable` returns a zero-initialized result.
- The macOS recipe selects Apple clang and ld from Xcode in its standard install
  location, with macOS 14.0 as the deployment target. The SDK identity covers
  the version and settings, the target header dependencies and libSystem link
  stubs. The recipe also binds Xcode's libtapi, libcodedirectory, libLTO and
  libswiftDemangle libraries used by the native tools. The linker provides
  ad-hoc signing. The native recipe uses `-O3` and audits libSystem imports for
  output (`___stdoutp`, `___stderrp`, `_fwrite`), termination (`_exit`),
  memory operations (`_memcpy`, `_memmove`, `_memset`, `_bzero`) and synchronous
  scheduling (`_dispatch_apply_f`). The recipe assumes sufficient stack under
  E-STACK and disables compiler-inserted stack helpers.

- On ARM64 and x86-64 Linux, the host recipe selects the distribution's Clang, LLD,
  musl headers, startup objects and static runtime archives. Its object-file check
  bounds the generated program's runtime references before static linking resolves them.
  The final ELF check covers the target and loader-facing layout. [Release recipes](../../kotowari/05-toolchain.md#73-build-recipes-01)

- On ARM64 and x86-64 Windows, Clang emits COFF and LLD links a PE32+ console image.
  The embedded runtime supplies byte I/O, memory operations and stack probes for the
  chosen ABI. The recipe checks the program object before linking and inspects the
  final machine type, section layout and Kernel32 imports. Linux cross builds
  preprocess and assemble the stack probe in separate Clang invocations under
  the measured ELF loader. Both steps are recorded in the recipe identity.
  [Windows recipe](src/recipe/windows.rs)

## Fixed array indices

For a fixed array of length `n`, the [index analysis](src/fixed_indices.rs)
can use `i & mask` directly if the constant mask is less than `n`. Either
operand can supply the mask. For `i % d`, the divisor must be a constant in
`1..=n`. This also works through short chains of immutable local copies.
A bounded walk also handles compound masks and sums such as
`(i & 7) +% 8` for a 16-element array. Both upper bounds must be known
and their sum must fit in `usize`. The analysis also runs on ordinary
functions inside services programs. Those programs retain their saved
slots for literal projections. Functions with services constructs retain
their original checks.

The emitter keeps the index computation and saves its result at the original
site. Checked mode skips only the redundant bounds fault. Release mode
skips the extra reduction modulo the length. Dynamic slices, mutable index
bindings, unknown divisors and empty arrays keep their existing behavior.

## Integer masks

Release emission evaluates straight-line `&`, `|`, `^` and `!` expressions over
direct integer locals of the same width. A 64-bit truth table covers every
combination of up to six independent input bits. The same identity applies at
every bit position, including both halves of a 128-bit integer.

The [optimizer](src/boolean.rs) reuses equivalent results, folds constant masks
and looks for a smaller expression in which each of up to six live inputs
appears once. It tries at most 35 pairs, checking the four combinations of
each pair against the other live inputs. Each accepted merge removes a
variable. When the all-zero row is one, the optimizer can factor the
complement and include the cost of a final NOT. For three live inputs it
also tries the six orders of a bitwise select, `z ^ (y & (x ^ z))`, and the
symmetric majority, `b ^ ((a ^ b) & (c ^ b))`. These forms reuse one input.
Each replacement must match the entire truth table. The portable schedule
requires an operation saving. A cost limit of seven distinguishes a
six-input complemented expression from a more expensive original.

ARM64 and Metal also accept equal-cost trees that shorten the longest
dependency chain. They exclude shared intermediates in this case. The
Sethi–Ullman estimate must stay within three live values and grow by at
most one. ARM64 can express a select with independent AND and BIC followed
by ORR. Metal keeps the XOR form. Checked masks are unchanged.
The cost estimate discounts shared intermediates. Earlier bindings remain available to
their other users. Each block starts fresh. Assignments, calls, indirect reads
and other unsupported statements end the current sequence. After 32 tracked
values or a seventh independent input, analysis starts fresh. The
[benchmarks](benchmarks/boolean/README.md) compare native execution across
two release builds.

## Target selection

The native build and verifier use [the same schedule](src/target.rs) for
each recipe. ARM64 recipes select ARM64. Other recipes and ordinary C
library exports use portable scheduling. The release driver accepts
`emit-c --release --tune portable|arm64|metal`. This only tunes the
emitted C expressions. It preserves the ABI, runtime and feature checks.

`emit-c --release --library-json --kernels` includes `sha256_kernels` with
`arm64` and `metal` entries alongside the source and header. Entries are
null unless the validated 0.1 program has the complete recognized
word-block graph, including the byte encoding and all constants. One
proof replay covers the source package. The templates are trusted backend
code. The caller checks ARM SHA2 availability, supplies message words and
round constants, and owns buffer sizes, address spaces and device dispatch.

The ARM64 template interleaves four independent chains and schedules the
first half of each message update ahead of the dependent half. Metal
groups two vectors, balances wrapping sums and reuses the middle majority
operand across rounds. The fixed budgets in `target.rs` limit live data.
They estimate scheduling cost without measuring physical register allocation.

## SHA-256 compression

The [release recognizer](src/sha256.rs) compares the complete executable
graph, including helper bodies and constants, after [normalizing a private
copy](src/sha256/normalize.rs). It checks choose and majority using all
eight one-bit input triples. It can regroup local wrapping sums, sort XORs
of two or three rotations on the same word and recognize rotate helpers
that combine disjoint shifts with OR, XOR or wrapping addition. The helper
requires literal rotation counts in 1–31. Expression trees must use
consecutive immutable temporaries with no escaping intermediate values.
The original Core remains available for every fallback.

Word input can go directly to
the ARM SHA2 instructions. A [prefix function](../kamotsu/tests/fixtures/sha256_prefix.mkt)
can also return the eight working words before feed-forward, along with
the portion of the message schedule it expanded. This lets callers resume
from an intermediate state. The native prefix requires disjoint state and
schedule arrays, 16–64 rounds and a multiple of four. A failed check
continues through the original Makoto body before any writes. Checked
emission and unsupported hosts retain that body too.

The [regression tests](../../toolchain/package-tests/c-sha.sh) compare every
permitted count with the portable result, check untouched schedule tails,
exercise alias guards and reject mutations to the recognized algorithm.

## Native loop optimizations

- A scalar loop headed by `i < end` can check a whole slice range once. On the
  guarded path, `offset <= len && end <= len - offset` establishes both the
  representability of `offset + i` and the validity of the subscript. The
  original loop handles a failed guard, including the order of checked faults.
- In a loop headed by `end - pos >= width`, a matching cursor increment
  proves that every complete window fits. An initial range check can cover
  all the fixed offsets inside that window. This lets the native compiler
  combine consecutive byte loads into machine words.
- Independent unit-stride writes can use bulk copy, fill or pointwise map
  kernels. The analysis checks the induction step, the exact data and scalar
  dependencies and all accessed ranges. A map can combine any number of
  same-type inputs with independent offsets. Inputs may overlap each other.
  Each input must be disjoint from the destination or start at exactly the
  same element. Otherwise the original loop preserves ordered reads and writes.
  A copy can traverse in either direction.
  A safe overlap uses `memmove` when the source order reads each original
  element before overwriting it. A copy with loop-carried dependencies takes
  the original loop. Checked builds vectorize total arithmetic. Both modes
  handle integer complement as XOR with a mask of the lane's width, preserving
  truncation before subsequent operations. For signed and unsigned right
  shifts and wrapping left shifts, checked builds can capture a loop-invariant count.
  The caller tests each distinct count against the element width before dispatch.
  On a failed guard the original loop reports the first fault in source order.
  After proof replay, release builds also admit ordinary addition, subtraction,
  multiplication and checked left shifts. The kernel masks captured shift counts
  to the word width, matching scalar release semantics even off-domain.
  The macOS backend estimates work from the number of
  operations per element and the element count. It uses joined workers for
  sufficiently large, compute-heavy maps. Simpler maps, copies and fills run
  on one thread. The interpreter executes source order.
- On AArch64, a 64-bit map with at most 64 operations and at least four
  multiplies along one dependency path interleaves eight independent elements.
  Each core can issue another multiply while waiting for an earlier result.
  The same kernel runs below the worker threshold and inside each worker.
  A scalar loop handles the remaining zero through seven elements.
- For repeated calls to the same read-only Boolean function containing a
  loop, the compiler can keep the returned value in the caller while its
  input bytes remain immutable. It recognizes repeated calls through ordinary
  wrapper functions and tracks which slice, constants and lengths each call
  uses. The first call still runs at its source position, including any
  checked fault. New external invocations start with fresh state. For
  repeated Norito string writes this shares the UTF-8 check while computing
  each frame's checksum over its own payload.
- A reflected CRC64-XZ reduction with the matching polynomial, initial state
  and final complement can use ARM PMULL or x86 PCLMUL. Long inputs use
  sixteen lanes on arm64 and eight on x86 with PCLMUL. Fused arm64 copies
  load eight 16-byte words before writing a 128-byte group, keeping the
  source bytes available for the lane folds across different buffer
  placements. The portable path
  uses lookup tables with four independent scalar CRC states. Recognition
  uses the Core instructions, so callers use ordinary Makoto.
- The MSB-first CRC-16/IBM-3740 byte and bit loops in a bounded prefix
  reduce four bytes per lookup group. On arm64 with PMULL and x86 with
  PCLMUL, prefixes of 64 bytes or more fold 16 bytes per iteration. The
  compiler matches the normalized executable Core, including the seed,
  polynomial, branch and loop bounds. An oversized prefix executes the
  original checked code and reports its original bounds fault.
- A byte-copy loop immediately followed by a checksum over the same source
  range can copy and checksum in a single pass. The emitter checks both
  ranges, the checksum bounds and disjointness before the first write.
  On failure the original copy and checksum preserve their order, including
  bytes written before a checked fault.
- A sequence of calls can share a copy when the final call checksums the
  destination. The compiler follows slice loans through helpers, including
  fields borrowed from an immutable input. A pending copy lives on the
  caller's stack. If the checksum ends at the end of the copied range, the
  runtime folds the preceding bytes and continues the CRC while copying.
  A backward move of the prefix and the pending suffix can move just the
  prefix. This requires a right shift no larger than that prefix and an
  immutable source disjoint from the move's destination. The runtime then
  copies the suffix directly to its final position. This handles length
  backpatches in nested compact fields. Intervening byte accesses check
  whether they observe the pending range, and checked faults publish the
  write first. Early returns complete any outstanding copy before leaving
  the group. Copies from temporary storage stay local.
- A unit-stride byte scan with a conditional action probes 16 bytes, then
  skips groups of 64 while every byte takes the empty branch. This covers
  high-bit tests and comparisons with a repeated byte. A length guard bounds
  each group. When a byte needs the conditional action, the loop locates it in
  source order. The last iteration uses the ordinary body so its local
  bindings retain their source values.
- The native backend recognizes the scalar UTF-8 sequence decoder, the
  eight-byte word walker, and the scalar decoder that delegates long suffixes
  to that walker. It compares fixed SHA-256 identities against the canonical
  executable Core, including every helper, operation, constant, check and
  branch. Renaming functions or moving them between modules preserves the
  match. Other implementations follow their own Core instructions. Only an
  in-bounds span uses the native validator. Empty spans skip pointer arithmetic.
  Clang targets arm64 with NEON table lookups and x86_64 with vector byte
  comparisons. Other targets execute the original Makoto loops. Both vector
  paths carry three preceding bytes between blocks and reject a truncated
  suffix using a zero-padded final block.
  [Scalar release example](../../examples/scalar-text/README.md) ·
  [UTF-8 block proof](../../formal/lean/Makoto/Utf8.lean) ·
  [Arm lookup equivalence](../../formal/lean/Makoto/Utf8Pairs.lean).
- Lean checks the arithmetic of guarded accesses, the dispatcher's chunk
  boundaries, the byte-distance guard and permutation independence of maps
  with multiple inputs in shared memory. Reading every input in a batch
  before its first store gives the same result as sequential execution.
  Other proofs cover simultaneous folds, the chosen copy direction and
  preservation of branches, return values and faults under predicate reuse.
  [Native loop proofs](../../formal/lean/Makoto/NativeLoops.lean).
  [Crc64.lean](../../formal/lean/Makoto/Crc64.lean) proves the scalar braid
  and the ordering of the Arm and x86 lane merges.
  [Crc64Fold.lean](../../formal/lean/Makoto/Crc64Fold.lean) proves the
  polynomial multiplication, Barrett reduction and final word against the
  reflected bit recurrence. It also proves that a prefix can supply the
  unfinalized register for a copied suffix, including the first little-endian
  word and the first hardware lane. When the length leaves 8–15 bytes after
  complete lanes, the hardware kernel consumes those bytes first. Lean checks
  the alignment shift, the separate full-word case and the seven-byte bound on
  the final scalar tail. The source audit checks the C coefficients, operand
  selections, cursor changes and register flow. Release evidence identifies
  the Core recognizers, native memory accesses, instruction lowering and runtime
  as trusted bootstrap components.

## Requests

None. The shared validator and the interpreter's `run_entry` API supply the
well-formedness check and entry observations.
