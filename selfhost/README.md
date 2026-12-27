# Makoto bootstrap toolchain

The [compiler](src/compiler.mkt), [local package driver](tools/package.mkt),
[source checker](tools/source.mkt), [proof search](tools/search.mkt)
and [witness audit](tools/audit.mkt)
are written in Makoto. A previous seed can rebuild them without Cargo,
Rust, Kamotsu, Lean or network access. The target is C11 on a 64-bit Unix
host. Shell scripts assemble the first inputs, invoke the C compiler and
linker, compare outputs and run tests. The generated runtime uses libc and
POSIX file operations. The measurements here are for macOS ARM64.

**This toolchain is experimental.** Use the production Kamotsu toolchain
for full source proofs, package releases and verification. The bootstrap
compiler emits runtime checks and accepts a subset of Makoto. It cannot
yet compile the complete standard library or external library catalog.

## Standard modules and imported types

A 0.2.0 toolchain manifest can import items from `std::bytes`,
`std::path`, `std::fs`, `std::env`, `std::json_text` and
`std::string`, among other modules. [Numeric clients](numeric-import-test.sh)
use `std::statistics`, `std::bigint` and `std::uint`. The package driver follows imports in
the original sources and binds implementations, contracts and proof
companions to the source lock. The [carried files](tools/standard.mkt)
are generated from the repository's standard library. No external copy
is needed by an installed driver. To compare the table with a checkout,
run the following command from the repository root.

```sh
sh selfhost/maintainer/standard-source.sh target/selfhost/makoto-seed
```

The [files client](owned-results-test.sh) joins a relative path, writes
a file once, checks a read limit and compacts its contents. The client
uses `?` to take ownership of the byte vector on success and propagate a
signed host error on failure. A match can inspect the successful value
as a shared byte slice. [String construction](string-import-test.sh)
and [snapshot lookup](environment-test.sh) use methods on imported
records. A host snapshot is taken on each call and can contain sensitive
data. It requires the environment and allocation effects. Test runs use
a synthetic environment.

This support covers a subset of standard imports. The source lock can
preserve the `use std::task;` language form, but the compiler cannot yet
spawn tasks. Generic collections and grouped module imports remain open.
An unresolved standard module stops lock generation.

The [generic record regression](generic-record-test.sh) exercises a single
specialization with one or two type parameters. In the supported cases
the compiler applies the same substitution to the implementation and
its companion before type checking. Multiple specializations of the same
record remain unsupported.

## Start without Rust

From a clean checkout or the root of the extracted bootstrap kit, run

```sh
PATH=/usr/bin:/bin sh selfhost/bootstrap.sh --snapshot
```

Use a C11 compiler as `cc` or set `CC` to its executable. The checkout
uses gzip and either `sha256sum` or `shasum`. The kit includes plain
`seed.c`. The bootstrap checks the starting translation's SHA-256 before
compiling it. The digest detects drift. Authenticate the checkout itself
before trusting the starter or its digest.

The bootstrap image is a generated translation of the Makoto compiler.
The verified S0 compiler, its independently verified package driver and
the self-compiled seed emitted identical bytes for this revision.
To inspect the starter and compare an independent regeneration from
the repository, use

```sh
work=$(mktemp -d)
gzip -dc selfhost/seed.c.gz > "$work/starter.c"
sh selfhost/bootstrap.sh --qualify
cmp "$work/starter.c" target/selfhost/makoto-seed.c
```

`--qualify` uses the production toolchain. To refresh the image, compare
the S0 output with a rebuild from the previous seed first. Compress the
matching C with `gzip -n -9` and record the SHA-256 of the uncompressed
bytes in `selfhost/seed.sha256`. CI compares both routes.
`--seed /path/to/makoto-seed` starts from an executable. With no arguments
the script uses a local executable in `target/selfhost` if present, or
the pinned snapshot otherwise.

To make a portable kit, run `sh selfhost/kit.sh`. It builds and tests an
isolated copy with the packaged sources before publishing
`target/selfhost/makoto-seed.tar.gz`. The initial C is a generated
bootstrap artifact. You must trust the starting seed and host toolchain.

The bootstrap first accommodates an older emitter, then requires two
generations of the current compiler to produce identical C and linked
executable bytes. The package driver discovers its own sources, creates a
source lock, and reproduces its own input, C and executable. It rebuilds
the compiler from its manifest and compiles every verification tool from
a locked package. Tests run before installation into `target/selfhost`.

`--snapshot` also requires the final generated C to match the starter and
verifies the exact framed inputs for five tools. The
[compiler](seed.qualification), [driver](package.qualification),
[statement checker](claims.qualification), [example checker](examples.qualification)
and [witness audit](audit.qualification) pins
commit to the input, the ordered statement archive and the number of
obligations. `makoto-derive` rebuilds that archive from source and proves
each statement independently. Authenticate all five files with the checkout.
They record externally checked translations of these frozen revisions.
They cannot establish completeness for arbitrary new source. `--seed`
allows development on changed sources without these pins.

To repeat the compiler check after installation, run

```sh
out=target/selfhost
"$out/makoto-package" locked selfhost "$out/compiler.seed.lock" > "$out/compiler.input" &&
    "$out/makoto-derive" qualified "$out/compiler.input" selfhost/seed.qualification
```

## Build a package

From either the repository root or the extracted kit, try a locked build
of the compiler itself.

```sh
out=target/selfhost
"$out/makoto-package" freeze selfhost "$out/source.lock" &&
    "$out/makoto-package" build-locked selfhost "$out/source.lock" > "$out/rebuilt.c" &&
    cmp "$out/makoto-seed.c" "$out/rebuilt.c"
```

| Command after `makoto-package` | Standard output |
| --- | --- |
| `tree DIR` | SHA-256 of a frozen export, including non-compiler files |
| `verify-tree DIR SHA256` | Same digest, after matching a trusted pin |
| `verify-catalog DIR EXPORTS` | Count of verified trees in a pinned export list |
| `source DIR` | Resolved input stream for the compiler |
| `lock DIR` | A `makoto-seed/1` source lock |
| `freeze DIR NEW_LOCK` | No output. Exclusively creates a new source lock |
| `locked DIR LOCK` | Resolved input after checking the lock |
| `build DIR` | Generated C |
| `build-locked DIR LOCK` | Generated C after checking the lock |

For a directory of immutable exports made from the revisions in
[`export-sources.toml`](../libraries/export-sources.toml), run

```sh
target/selfhost/makoto-package verify-catalog "$CATALOG" libraries/export-sources.toml
```

This offline check reads the repository's ordered catalog format. Each
entry has a GitHub URL, a 40-digit revision and a SHA-256 tree pin.
It reads the named directories only. Trust the catalog separately.
The [tree reader](tools/tree.mkt) sorts relative path bytes and hashes
each Git file mode, space, path, NUL and binary content digest in order.
It rejects symbolic links within an export, Git metadata and special files.
Keep the root and its ancestors stable while checking. The limits are
8,191 files, 32 directory levels, and 16 MiB each for a single file and
the complete index. A tree digest establishes content equality with the
pin. Compilation and proofs require their own checks.

The driver reads `Kamotsu.toml` and `src/main.mkt`, follows leading
`mod` declarations, and resolves transitive local path dependencies with
`[library]` module lists. The [package tests](package-test.sh) exercise
standalone libraries and trees with shared dependencies. Each dependency
inherits the intersection of its requested capabilities and those granted
by its ancestors.
A root may declare a direct dependency module explicitly. The
[resolution checks](explicit-test.sh) cover declaration order, shared
dependencies, repeated names and transitive visibility. The
[codec check](maintainer/codecs.sh) independently reconstructs the
source stream for a real three-dependency driver.
Manifest support is deliberately narrow. The bounds are 65,535 bytes
per manifest, 128 modules and 128 dependencies per manifest, 16 dependency
edges per path and 16 MiB per input buffer. Paths may name subdirectories
or [ancestors](parent-test.sh) with leading `..` components, including `../..`. The driver resolves up to 1,024 packages. It
rejects cycles and incompatible identities. Shared dependencies receive
only capabilities granted on every incoming path. A lock can describe
`io`, `alloc`, `env`, `fs`, `time`, `rand`, `net` and `thread` requirements.
Resolution alone does not provide these runtime services. Library roots use a
synthetic empty entry point. Use `-DMAKOTO_TEST` to run library tests.

For a library with a supported `[generator]` recipe, the resolver
checks the Wasm header, the tool digest and the ordered input digest.
It requires the listed outputs to be present among the locked sources.
The [recipe tests](recipe-test.sh) change capabilities, file contents
and paths. Reproducing generated outputs from the tool is still open.

The lock is a SHA-256 digest of a domain tag and NUL-delimited manifest,
name, implementation, specification and proof bytes in resolution order. Preserve
the lock separately. It detects changes to those bytes. It does not pin
the host tools or a release policy. `freeze` creates a new file only after
successful resolution. It checks writes, synchronization and close. Never
use a file from a failed command. An interrupted write can leave a partial
file. Choose a fresh path outside the source tree and keep production locks
separate. The driver never fetches packages or runs generators. Both the resolver and audit assume
trusted containing directories. Only the final path component is opened
with symlink rejection. Neither command enumerates unrelated directory
entries. Keep the source tree immutable throughout a build or audit.

## Verify a locked source package

The [source checker](tools/source.mkt) implements the experimental
`makoto-seed-affine/7` profile. The following commands use a previously
built kit or a bootstrapped checkout. They require no graph export,
production compiler or proof service.

```sh
set -eu
out=target/selfhost
work=$(mktemp -d)
for name in transfer fill search mask codec divrem ledger; do
    pkg=examples/$name
    "$out/makoto-package" lock "$pkg" > "$work/$name.lock"
    sh selfhost/release.sh build "$pkg" "$work/$name.lock" "$work/$name"
    sh selfhost/release.sh verify "$pkg" "$work/$name.lock" "$work/$name"
    "$work/$name/program"
done
```

Keep the source lock separately. The two-file bundle is unsigned. To
check it, the shell driver rebuilds the executable from independently
verified source and compares the bytes without executing the supplied
program. Reproduction requires the same host C compiler, linker and
target. This local format has no production policy or review status.

* `makoto-source prove DIR LOCK` derives ordered obligations, generates
  weights and replays the serialized witness for each before writing
  a proof stream to standard output. The header binds the profile,
  source lock and exact compiler input. Each claim binds a graph digest,
  source site, class and ordinal. The inner arithmetic encoding is
  shared with the production direct witness checker.
* `makoto-source verify DIR LOCK PROOF` independently constructs each
  obligation from the locked sources. It consumes one certificate per
  claim in order and runs the [kernel](../crates/kamotsu/src/native_proof/kernel.mkt)
  without invoking search. Missing, extra and malformed evidence fail.
* `makoto-source emit DIR LOCK PROOF` verifies again, then compiles the
  same memory buffer. Check its exit status before using generated C.

The [executor](tools/execution.mkt) checks all functions over fresh
bounded inputs, plus concrete examples, tests and calls. It supports
Booleans, unsigned scalars, exclusive scalar loans, comparisons,
addition, subtraction, early returns and selected output calls.
Preconditions are premises at entry and obligations at call sites.
Each exit has its own postcondition checks. Contracts use mathematical
addition and subtraction. Executed operations require range proofs on
the reached path. The checker assumes successful host I/O.

The second profile revision adds induction for straight-line loops with
invariants and an unsigned decreasing measure. The [executor](tools/execution.mkt)
checks the invariant at entry, replaces writable values with arbitrary
values, assumes the invariant and checks the body under the guard.
It proves preservation and strict decrease, then checks the continuation
under the invariant and negated guard. A symbolic `u32` buffer tracks its
length and one arbitrary word. A store distinguishes that index from the
unchanged indices. Quantified properties can inspect current and entry
values at the bound index. The original [fill program](../examples/fill)
exercises both properties.

Revision 3 adds guarded paths and early returns inside loops, plus
`Option<usize>` constructors and two-arm matches. The [ordering rule](tools/ordering.mkt)
checks the full two-index definition of nondecreasing order up to renaming.
It proves adjacent comparisons for concrete inputs and instantiates both
directions of the order at symbolic reads. The unsigned midpoint rule
requires a separate proof of `lo < hi` and treats `lo + (hi - lo) / 2`
as any index in that half-open interval. The [search program](../examples/search)
checks the successful lookup and the quantified absence guarantee.

Revision 4 checks `u32` XOR expressions, pure two-word model functions
and calls to lemmas in proof companions. It represents an XOR expression
by the input words occurring an odd number of times and the combined
constant mask. Equal representations denote the same word. Each lemma is
checked for arbitrary arguments and at calls. The `by bits` annotation
never discharges a claim on its own. The [mask package](../examples/mask)
exercises the lemma, concrete cases and the symbolic identity.

Revision 5 checks the [codec](../examples/codec) on arbitrary 16-bit
words and byte pairs. The verifier represents each word by two bytes,
tracks the order of the lanes through shifts, masking and disjoint
addition, and proves that a narrowing cast discards only zero bits.
It checks two-element sequence models and the stated bounds of the
mathematical integers in the proof companion. The [runtime tests](codec-test.sh)
also exercise all 65,536 words.

Revision 6 checks [signed division](../examples/divrem). The
[translator](tools/truncation.mkt) recognizes exact definitions of
truncation and absolute value up to renaming. A machine division or
remainder requires a nonzero divisor and excludes the minimum word
paired with −1. The mathematical model still covers that pair. Each
symbolic operand pair shares quotient and remainder variables. Only the
product with the same divisor may simplify to the dividend minus the
remainder. Signed remainder bounds are trusted arithmetic facts.
Equating Euclidean and truncated division requires a separate sign proof.

Revision 7 verifies [ledger](../examples/ledger) for arbitrary slice lengths.
The verifier matches the prefix sum and its update lemma up to binder
renaming. It checks the base case, recursive descent, recurrence and
frame conditions for changes at a single index. A call must establish
the index bounds and the update lemma before changing the total.
The [execution checks](ledger-test.sh) cover mutable word slices, snapshots,
checked compound writes, both unit tests and the three transition examples.

Concrete calls inline up to 32 iterations
over at most 16 words. Unsupported operations and exhausted bounds fail
closed. Other limits include 16
arguments, 16 independent scalar variables, 512 arena nodes, 512 claims
per item, 128 rows per branch and 128 counterexample branches. This is
a separate source interpretation. It does not regenerate the production
Core or Ukehi statements. The source-to-C translation and host toolchain
remain trusted. See the [source tests](source-test.sh) for false source,
proof and artifact mutations.

## Compile a single file

```sh
cat > target/selfhost/demo.mkt <<'MKT'
fn square(x: u64) -> u64 { return x * x; }
fn main() uses io {
    print_uint(square(12));
    println();
}
MKT
target/selfhost/makoto-seed < target/selfhost/demo.mkt > target/selfhost/demo.c &&
    cc -std=c11 -O2 target/selfhost/demo.c -o target/selfhost/demo &&
    target/selfhost/demo
```

The program prints 144. Discard any partial C output on a nonzero compiler
exit. A failed runtime check exits with 101.

* `input.sh DIR module ...` frames a trusted root and explicitly listed
  modules and companions with `#file`, `#spec` and `#proof` markers.
  [Module dependencies](src/modules.mkt) can point in either direction in
  the file list. The compiler rejects cycles across the implementation,
  specification and proof sections. The graph holds up to 8,192 modules
  and 65,535 cross-module references. Private functions with the same
  name can coexist in different modules. Qualified calls and explicit
  imports of public functions and constants are supported.
  The [module tests](module-graph-test.sh) also cover nested `break`
  statements and evaluation of scalar discards such as `let _ = f();`.
* The seed supports Boolean values, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `i32`, `i64`, [`i128`](signed-wide-test.sh),
  checked arithmetic and casts, bitwise operations, private numeric
  constants, byte arrays, fixed `[u16; N]`, `[u32; N]` and `[u64; N]` parameters and returns,
  [private array aliases](alias-test.sh) and [named lengths](named-length-test.sh).
  A length may use one unambiguous literal `usize` constant in the same
  module. The compiler also supports typed conditional initializers,
  direct calls, loops, assertions, scalar and fixed byte-array options,
  fieldless enums, exhaustive matches, records and shared field borrows.
  The [Result tests](result-test.sh) cover `Ok` and `Err` construction,
  matching both arms in postconditions and propagating an error through
  `let value = call(...)?;`. Success values can be scalar, unit or a
  Copy record. Errors may be scalar, fieldless enums or Copy records.
  A change
  of error type fails. The [record Result tests](record-result-test.sh)
  exercise `is_ok`, `is_err`, contracts over mutated slices and all 40
  examples in `uuid`. The [observer tests](measure-test.sh) check
  `unwrap_spec` and `err_spec` on guarded variants and mixed-width loop
  measures. A reached observation of the wrong variant traps. The
  [subslice tests](extent-test.sh) permit a final `a.len()` endpoint
  on the same borrowed array while rejecting a second use in the call.
  The [numeric tests](number-test.sh) cover octal literals, separators,
  malformed digits and overflow. Expressions can infer `u128` for unsuffixed
  literals above `u64::MAX`. Array lengths still require `usize` values. The [wide tests](wide-test.sh) cover high-bit comparisons,
  checked and wrapping operators and narrowing. [Specification integers](model-integer-test.sh)
  grow beyond 128 bits using the [Makoto magnitude library](runtime/magnitude.mkt).
  The compiler translates this module before user code, with separate
  symbols. Larger values use immutable arrays of 32-bit words. A predicate
  releases its temporary arrays after the final Boolean is computed.
  Allocation failure traps. The [magnitude tests](magnitude-test.sh)
  reproduce the embedded module using [its source printer](runtime/source.mkt)
  and check decimal and hexadecimal constants, carries, signed Euclidean
  division and conversion back to machine integers. Checked narrowing
  verifies both bounds before conversion. The [scalar match tests](match-test.sh)
  check literal values across radices, signed minima and exhaustive
  Boolean, byte and 16-bit cases. Wider integers need a final wildcard.
  The [ownership tests](owner-test.sh) cover final transfers of an owned
  field. The [model tests](model-chain-test.sh) check private predicates,
  imported calls, cycles, nested lemma assertions and byte transitions.
  Selected word operations also
  support explicit wrapping. The [string tests](literal-test.sh) exercise
  hexadecimal and NUL escapes, raw UTF-8, 65,535 decoded bytes and every
  byte value. The emitter uses three-digit octal escapes for bytes that
  could otherwise change meaning when adjacent digits reach the C compiler.
  The [search tests](search-test.sh) cover dependent bounded quantifiers,
  sequence predicates, option results and scoped payload bindings.
  The [mask tests](mask-test.sh) exercise binary literals and runtime checks
  for proof blocks, lemma calls and assertions.
  The [codec](codec-test.sh) and [division](divrem-test.sh) tests exercise
  fixed byte-array returns, model sequences of up to 32 integers, checked
  sign and magnitude arithmetic for specification integers, Euclidean division in
  specifications and signed truncation in executable code. Running
  generated C requires compiler support for `__int128`. Direct recursive
  calls with a declared unsigned parameter as the [measure](decreases-test.sh)
  check strict descent at runtime. A [recursive budget](budget-test.sh)
  may also subtract an unsigned counter from a scalar or an unsigned field
  of a by-value parameter. Underflow or failure to decrease traps.
  Recursive models check a depth limit of 1,024.
  Compile generated C with `-DMAKOTO_TEST` to run its `#[test]` functions
  in declaration order when present. Test functions must take no arguments
  and return no value. They cannot have preconditions.
  The seed infers selected local types from literals, calls and conditional
  arms. Other initializers require explicit types. Arguments are evaluated in order. Checks cover
  bounds, division, overflow, shift counts, loop invariants and measures.
  The [fill tests](fill-test.sh) cover mutable `u32` subranges, chained
  comparisons, entry snapshots and bounded universal predicates.
* Buffer support includes byte slices, fixed arrays, selected mutable
  loans, exclusive scalar parameters, word slices and `Vec<u8>` with
  fallible reservation, capacity queries and owned returns. The
  [signed vector tests](signed-vector-test.sh) cover `Vec<i64>` fields,
  indexing, removal and exclusive loans. They check that the compiler
  keeps signed values separate from `Vec<u64>` and `Vec<usize>` even
  when the target stores them in the same number of bytes.
  [Optional vectors](slot-option-test.sh) can return a freshly allocated
  buffer or signal allocation failure. A local match transfers that
  buffer once. The [connection pool test](maintainer/README.md#reqwest-pool)
  uses all three element types in the original Reqwest record.
  The [collections client](collections-client-test.sh) builds and runs
  the standard library's owned string table in both modes.
  The [Tokio module tests](maintainer/README.md#tokio-module-tests)
  cover selected channels, semaphores and task management. Effects
  include `io`, `alloc`, `env`, `fs`, `time`, `net`, `thread` and `rand`. The [services
  tests](services-test.sh) exercise the system entropy source, monotonic
  and wall clocks, deadline sleeps, anonymous temporary files and unlink.
  The host provides argument access
  and handles for files and directories. Mode 0 opens for reading, mode 1
  exclusively creates files with permissions limited to 0600, and mode 2
  opens a directory. The [host tests](directory-test.sh) exercise directory
  entries, file metadata, hard links and positioned reads. The runtime checks
  offsets, handles and operation direction. A locked all-0.1 closure
  with I/O permission starts with `#io01` to preserve legacy I/O rules.
  The [compatibility tests](io-compat-test.sh) check fresh scratch byte
  slices, nested conditional Option values and rejection of missing
  effects in 0.2 and unframed input. `os_wipe` uses volatile stores
  over the supplied mutable byte range. Paths must fit in 4,095 bytes.
* The [socket bindings](maintainer/README.md#local-transport-tests) cover
  TCP listeners, accepted streams and verified TLS 1.3 connections.
  The compiler emits OpenSSL bindings only when the program references
  TLS primitives. Such a program needs OpenSSL headers at build time
  and links with `-lssl -lcrypto`. The bootstrap tools themselves do
  not require OpenSSL.
* Inputs are bounded at 16 MiB. Delimiter, expression and block depth are
  bounded at 128. Calls have at most 256 arguments. Sufficient stack and
  successful host I/O remain environmental assumptions.

Three complete local library packages and their conformance programs now build
from their original manifests. The [language tag tests](language-tags-test.sh)
exercise record fields, private constructors and the parent dependency.
The [IP address tests](ipaddr-test.sh) exercise fixed byte loans, entry
snapshots and proof companions. The [HTTP/1 tests](http1-test.sh) exercise
ten modules, option propagation, mutable index slices, range loops,
`continue` and guarded proof assertions. All run in both modes.
The optional `sh selfhost/maintainer/conformance.sh target/selfhost`
command in a repository checkout also runs three original Python 3.12
reference suites. With the pinned external exports, run
`sh selfhost/maintainer/linked.sh CATALOG` to check the source locks
and run the original `adler2`, `memchr`, `unicode_ident`, `hex`, `base64`,
`num_bigint`, `byteorder`, `subtle`, `http` and `httparse` tests in both
modes. The same script checks `zeroize` on mutable subranges and `ctr`
on counter vectors. The [enum tests](enum-test.sh) and [additional
library checks](extended-test.sh) use the original pinned source closures.
The [record tests](records-test.sh) also compile `arrayvec`, `aead`,
`crc32fast` and `bytes` and exercise rejected contracts and invalid borrows.
The [CTR proof check](ctr-test.sh) independently regenerates and establishes
26 safety statements and rejects a changed shift even with matching pins.
The [AEAD check](aead-test.sh) derives and establishes 54 statements for
record lengths, options, buffer operations and examples. The [UTF-8 test](utf8-test.sh)
runs `simdutf8` on every one- and two-byte input. The [16-bit array tests](halfword-test.sh)
run five AES and two module lattice tests and their original drivers,
including all 16 packing widths, in both modes. They also cover checked
shift assignments with `u32` counts and indexed match assignment.
The [word array test](word-array-test.sh)
runs `chacha20` and checks fixed-width borrows and copies. The
[record array tests](aggregate-test.sh) run `sha1` and `sm3` and check
snapshots, assignment, field loans and non-Copy restrictions. The
[64-bit array tests](fixed64-test.sh) exercise `keccak`, `poly1305`,
`sm4` and `polyval`, including repeated array literals in examples and
comparison of the two modes on 704 batch cases.
The [nested record tests](nested-test.sh) exercise qualified record names,
field projections, mutable borrows and streaming updates in `blake2`,
`ghash` and `chacha20poly1305`. The conformance runners for
`chacha20poly1305` and `argon2` also run in both modes.
The [nested array tests](deep-test.sh) exercise the original `blst` and
`iroha_pasta` dependencies, optional fixed arrays and by-value branch
results. The [transition tests](transition-test.sh) bind each proposed
output separately. They check preconditions and save the input state
before evaluating postconditions over all the proposed outputs together.
Mutable slices retain their original length. A vector literal uses its
element count as capacity. This includes scalar and Result examples
using the earlier equality syntax. The [vector suite](maintainer/vectors.sh)
runs additional Makoto conformance checks against pinned dependencies.
Run `sh selfhost/maintainer/vectors.sh "$CATALOG"` from the repository.
The [projection tests](projections-test.sh) cover `blake3`, `sha3`,
`ed25519`, `bech32` and `percent_encoding`. The `itoa` tests compare all
364 formatter rows across both modes, including signed and unsigned extrema.
The [lock inventory](maintainer/README.md) checks all 113 library roots.
It keeps the seven compatibility experiments in their own directories.
The [array model tests](model-array-test.sh) compile the unmodified
`sha2` package, including array-valued specification functions and
snapshots of old array contents. Checked builds run the example contracts
and exercise wraparound, length and postcondition controls.
The [field array tests](field-array-test.sh) exercise index, Boolean
and signed arrays in records, loans into disjoint fields and imported
models and constants. [Ciborium](ciborium-test.sh) checks every proposed
result in its 41 examples. The [slot tests](slot-test.sh) exercise
`Vec<usize>`, mutable scalar `u128` loans, type errors and range traps.
The [removal checks](removal-test.sh) exercise `vec_remove` for byte
and index vectors, `slice_swap` on mutable slices and checked Result
projections. They include eleven runtime traps and 26 source refusals.
The linked [HTTP/2 checks](h2-test.sh) cover 95 examples and executable
frame and HPACK cases. The [body scanner checks](body-close-test.sh)
compare balanced body spans with token-by-token scans of the compiler.
The [additional conformance runners](maintainer/README.md)
exercise the original packages and a separate PBKDF2 compatibility fixture.
Full production source releases for the libraries remain open.

The [transition tests](transitions-test.sh) check scalar reference
updates and scope across example contracts. The [pattern tests](pattern-test.sh)
cover optional model inputs, enum results, dependent bounded existence
and byte prefixes. [Operand tests](operand-test.sh) exercise immutable
ghost snapshots of mutable bytes, scoped match captures, byte field
subranges and qualified model constructors. Checked and wrapping casts
through `i8` and `i16` are supported as intermediate conversions. These
widths are not general-purpose storage types in this compiler.

Use [the linked runner](maintainer/linked.sh) with the pinned exports
to exercise [Norito](norito-test.sh) and [JSON](serde-json-test.sh).
The Norito test checks the original source lock, 31 test calls in each
mode and the presence of all 172 checked example predicates across
Norito, SHA-2 and SIMD UTF-8. These counts describe executable checks.
The [pair tests](pair-test.sh) cover two-element tuples of scalar or
copyable nominal values, projections, optional results, and closed
examples. Run `BIN=target/selfhost sh selfhost/maintainer/uint.sh` from
the checkout to compile the locked `std/uint` package in both modes.
It runs 73 checked examples and changes a proposed sum to test refusal.
The [record index checks](record-index-test.sh) exercise aliases and
name resolution across modules with identically named records.

The [big integer tests](bigint-test.sh) check `BigInt` and `BigUint`
literals, signed division, bitwise operations, arithmetic right shift
and checked conversions. The [runtime](runtime/magnitude.mkt) performs
limb arithmetic in Makoto. Generated C allocates buffers and retains
large immutable values until the enclosing predicate ends or the
process exits. This can use considerable memory in long computations.
For the locked `std/bigint` package run
`BIN=target/selfhost sh selfhost/maintainer/bigint.sh` in the checkout.
This includes decimal parsing and formatting, all 15 original examples
and a changed digit that must fail. General big integer constants and
patterns remain outside this subset.

The [Iroha tests](maintainer/iroha-records-test.sh) use the original
exported sources, including imported constants, array fields, borrowed
byte literals, and owner returns. From the checkout run the following
commands with a pinned catalog.

```sh
out=target/selfhost
sh selfhost/maintainer/iroha-records-test.sh "$out/makoto-package" "$out/makoto-checked" "$CATALOG"
```

The [base32 tests](base32-test.sh) exercise the original data encoding
package, including all single-byte round trips. [Payload tests](payload-test.sh)
cover scalar arguments of Copy enum variants. [Forward declarations](forward-test.sh)
support record fields whose type is defined later in the module.
[Snapshot tests](snapshot-test.sh) exercise file identity and checked
file access. [Loop controls](loop-clauses-test.sh) check conditional
invariants and measures through `continue` and `break`.

The tests run the unchanged Kagemusha CRC-64 and refusal modules, the
CRC-32 module from `flate2`, Unicode tables from `serde_urlencoded`, HTTP
date formatter from `actix_web` and byte helpers from `reqwest`,
including their companions. The
[Unicode driver](tests/extra.mkt) checks examples, ranges, ASCII results
and lowercase behavior over all 1,114,112 code points. These are execution
checks on individual modules. The seed reads companion signatures and
effects. It emits entry checks for supported Boolean `requires` expressions
over parameters and constants, including `.len()` and supported calls to
pure specification functions. Inline postconditions also run on each exit.
The `makoto-checked` compiler additionally enforces supported companion
postconditions and rejects unsupported ones. Checked byte sequence equality
and concatenation can require snapshots of mutable inputs at entry. A
failed snapshot allocation traps. Runtime checks use machine arithmetic.
The separate source verifier covers only the subset described above.

## Audit an existing release

The [HTTP/1 checks](http1-head-test.sh) use
`makoto-qualified-statements/6` with an explicit module boundary.
The pin authenticates the entire HTTP/1 source input. Obligations are
regenerated and checked only through the named module. Run
`makoto-derive inventory-through INPUT h1_bytes` for the first 46, or
use `h1_head` for the first 208, including those 46. The other 2,624
package statements remain outside the latter check. The bootstrap runs
both scopes, including edited-source and import controls.

Under `makoto-qualified-statements/7`, the [request check](http1-request-test.sh)
uses `inventory-linked INPUT h1_request` through the request module.
The [response check](http1-response-test.sh) uses
`inventory-imports INPUT h1_response` for the response and its imports.
They authenticate 364 and 355 statements with 208 in common, covering
511 distinct statements. Revision 8 adds the [chunked](http1-chunked-test.sh)
and [target](http1-target-test.sh) scopes. Use `inventory-ranges INPUT`
with `h1_chunked` or `h1_target` for 359 or 308 statements, each
including 46 shared byte obligations. Together these checks cover 1,086
distinct statements. Revision 9 adds [fields](http1-fields-test.sh) and
[framing](http1-framing-test.sh). Use `inventory-models INPUT` with
`h1_fields` or `h1_framing` for 463 or 638 statements. Across all
scopes this covers 1,678 distinct statements. Revision 10 checks those
same statements in [package order](http1-ordered-test.sh). Use
`inventory-ordered INPUT h1_target` to reproduce the first eight modules
as one stream. Revision 11 adds [the writer](http1-writer-test.sh).
Its import closure has 1,299 statements, including 661 new ones. The
first nine modules contain 2,339 distinct statements. Revision 12
covers all 2,832 via [the package test](http1-package-test.sh), including
493 CORS statements. Use `inventory-library INPUT h1_cors` to reproduce
the complete ordered stream.

The [SM4 safety check](sm4-proof-test.sh) uses
`makoto-qualified-statements/4` for 88 statements involving word arrays,
bounds, shifts and termination. The [POLYVAL safety check](polyval-proof-test.sh)
uses `makoto-qualified-statements/5` for 52 statements including field
updates and range preservation. Use `inventory-words` and
`inventory-mutable` respectively to inspect the generated statements.
Each test checks both pinned digests and rejects edits with independently
recomputed digests. These checks cover the declared safety contracts.
They make no claims about cryptographic security.

The [serialization proof check](ed25519-proof-test.sh) uses the
`makoto-qualified-statements/3` pin with the matching 0.1 package lock.
It verifies the 81 source statements for `ed25519` byte serialization.
The [buffer checker](tools/buffers.mkt) handles guarded updates and
elementwise equalities under the original slice bound. This scope
excludes signature verification and cryptographic properties.

The [IP address proof check](ipaddr-proof-test.sh) regenerates 673
statements from the library, its contracts and its proof companion.
The `makoto-qualified-statements/2` pin enables [aggregate reasoning](tools/algebra.mkt)
and [integer elimination](tools/integers.mkt). It uses the source statement
to build inequalities and combines them with nonnegative weights. Overflow
or an exhausted bound cannot establish the claim. The checker still needs
a trusted inventory pin and the checked source declarations. Earlier
`/1` pins do not opt into the additional proof rules.

The [language tag proof check](language-proof-test.sh) regenerates all 399
statements from the unchanged library and establishes them in Makoto.
It checks 364 body goals, seven declaration goals and 28 goals for 14
companion examples. Six changed inputs fail under the original pin and
again with their own independently exported statement digests.

The qualified checker [expands flat records](tools/optional.mkt) in
declaration order, compares every field and checks predicate congruence
on outer arguments. It checks guarded integer subtraction consequences
over mathematical integers. The [quantifier checker](tools/quantified.mkt)
unfolds at most two levels of specification calls. It enumerates closed
integer intervals with endpoints between 0 and 64. For symbolic goals
it checks an arbitrary fresh index, splitting below, at and above a
boundary when necessary. Its negative case requires a checked
counterexample or an independent proof of the whole enclosing formula.
Unsupported shapes and exhausted limits can leave obligations open.

Run the checks in the kit with

    out=target/selfhost
    sh selfhost/ipaddr-proof-test.sh "$out/makoto-derive" "$out/makoto-package" libraries/ipaddr
    sh selfhost/language-proof-test.sh "$out/makoto-derive" "$out/makoto-package" libraries/language_tags
    sh selfhost/quantified-test.sh "$out/makoto-seed"

These additional rules apply only to source-generated statements in
qualified and inventory modes. Production witness replay, the approved
kernel and release requirements are unchanged.

The qualification is reproducible over a pinned, already type-checked
source closure. The renderer supports one module defining simple
specification functions. Each checked call has up to four used integer
or list parameters and an integer or proposition result. It accepts
literal arguments, variables and supported sequence operations.
Symbolic checking handles at most one local universal in a conclusion.
It can discard an entire quantified hypothesis, which only strengthens
the proof obligation. The tests include missing and wrong-typed calls,
distinct and equal lists, non-unit steps, excluded endpoints, descending
intervals and negative conclusions.

The optional example archive contains an unreviewed S0 release, its
package, direct graph export and optional statement inventory.
Extract it beside the kit and follow
its README. It needs no Rust tools for replay. The supplied pins are for
demonstration. For an independent check, obtain both pins separately.

```sh
out=target/selfhost
"$out/makoto-integrity" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-examples" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-derive" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-audit" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" \
    "$direct_graph_jsonl" "$graph_sha256_hex" "$package"
```

The [example checker](tools/regenerate.mkt) reads the pinned companion
sources, regenerates the example statements and matches their IDs, order
and goal digests in the Ofuda. It proves those contract instances without
the observer, graph export or witness search. It does not prove that the
implementation satisfies those contracts on arbitrary inputs.

The [declaration and body checker](tools/derive.mkt) works from the same
pinned sources. It establishes declaration conditions and supported
function bodies, including checked arithmetic, indexed reads, calls,
branch joins and loops. It reports the two counts separately. A
successful exit in the default mode covers the supported subset only.
Unsupported bodies can be omitted. Count those as open when assessing
source coverage. Use the following for a complete inventory check.

```sh
"$out/makoto-derive" strict "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
```

Strict mode includes the companion examples, checks the entire ordered
list of obligation IDs and digests against the authenticated release, and
requires an independent proof of every statement. It needs no observer,
exported graphs or proof search over the supplied evidence. It supports
the compiler and driver packages with flat modules and an empty package
definition set. The proof concerns those source statements. The generated
machine code and the semantics of each production witness selector remain
separate qualification tasks.

To replay supported witness families as well, use

```sh
"$out/makoto-derive" replay "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
```

This runs the strict checks and independently [lowers](tools/lower.mkt)
each direct statement to a graph. The [receipt reader](tools/receipts.mkt)
rechecks each witness digest, identity and profile, then sends the
direct weights and derived graph to the embedded kernel. Congruence,
bounds and division-free integer relations require an independent proof
under the corresponding rule and replay of the exact singleton matrix.
The congruence rule includes Boolean case analysis. The integer relations
rule also checks order constraints. It rejects divisions and remainders. Unsupported direct
translations and failed replays are rejected. The [receipt checker](tools/receipts.mkt)
also evaluates unprepared closed contextual examples and selected
closed constructor projections from explicit vector literals. It
checks both the literal elements and their capacity. The [component checker](tools/component.mkt)
selects connected hypotheses and uses ordered congruence on supported unprepared
slices. These checks require the exact singleton witness. For supported
focused scalar countdowns it reconstructs the retained columns and
replays the contradiction row at that width. Other envelopes, including
pruned cut lists, are decoded only.
Their statements still need independent proofs. The release and source
pins must be trusted, and this command does not rebuild the executable.

On the same inputs, `replay-sliced` also checks [focused slices](sliced-focus-test.sh).
The `replay-countdown` mode additionally checks [recursive arguments](countdown-test.sh).
Each mode reconstructs the supported cases from the pinned source and
reports the number of envelopes it could only decode.
Use `replay-tree` for the additional tree cases and `replay-abstract`
to include [observation data](observed-data-test.sh). The
`replay-focused` mode also checks [multi-row witnesses](focused-data-test.sh)
against the reconstructed columns and row order. Use `replay-context`
with the same arguments to additionally replay [unprepared contextual
and focused singleton witnesses](context-data-test.sh). The checker
reconstructs the signed cells from the regenerated statement before
applying the supplied multipliers. A standalone sparse envelope can be
decoded independently of its enclosing certificate. Its selection is
still outside this replay mode. An exhausted bound or
unrecognized case cannot establish a new proof.

The optional `replay-grounded` and `replay-cases` commands accept
the same arguments as `replay-context`. They add checks for grounded
arithmetic components and [Boolean case splits](cases-test.sh).
The [archive tests](archive-test.sh) exercise a 128 MiB aggregate limit.
The limit for individual source files remains 16 MiB.

The [Norito statement generator](tools/legacy.mkt) reads a locked 0.1
package and emits a NUL-framed archive of IDs and statements. From the
checkout run the following commands to reproduce all 2,804 statements
from the included source closure. The test compares every byte and
checks modified sources and locks. A matching archive establishes
statement identity. Proof replay requires a separate check.

```sh
out=target/selfhost
sh selfhost/norito-definitions-test.sh "$out/makoto-models" "$out/makoto-package"
"$out/makoto-models" selfhost/norito-pinned/norito selfhost/norito.sources archive > "$out/norito.statements"
```

For an archive with a statement inventory, the following check establishes
all the supplied statements without requiring a graph export.

```sh
"$out/makoto-claims" verify "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package" "$statements"
```

It fails if even one statement is unsupported. It authenticates the
release and binds the definitions, goal order, statements, prelude,
kernel build and aggregate base. It then tries to establish every
statement directly without consulting the supplied witnesses for proof.
It supports the empty package definition set used by this bootstrap.
`makoto-claims extract < syntax.json > statements.bin` converts the
production observer's syntax stream. Each decoded statement is limited
to 262,143 bytes, each ID to 65,535 bytes and the complete output to
128 MiB. The reader accepts up to 1,024 outer binders and 1,024 hypotheses
per statement. Use the observer for a separate export from production
Core to compare with the Makoto source inventory.

The integrity and graph audit commands accept an optional package directory. Both check the
Ofuda ID, artifact digest and size, empty assumption ledger, summary, and
each referenced evidence digest and its base, goal, ID and profile. They
read a subset of canonical JSON with sorted keys, unescaped printable
ASCII strings and signed 64-bit integers. With a directory they derive
the flat 0.2 source inventory, check roles and hashes of the manifest,
policy, modules and companions, and recompute the source tree digest.
The inventory supports up to 512 modules including `main`.

`makoto-audit` also checks the separate SHA-256 pin of a JSONL export
from the production direct receipt observer. It binds records in order
to the evidence digests and obligation IDs. From the supplied node graph,
roots and column count it derives every counterexample matrix, ignoring
the observer's expected matrices. It decodes the released direct weights
and runs the [Makoto kernel](../crates/kamotsu/src/native_proof/kernel.mkt).
Positive rows are validated on input. Negated rows are materialized
when first reached, then reused by sibling branches. Both share 65,534
arena words, including the initial contradiction row. Exhaustion fails
the expansion without producing a matrix.
A separate producer attempts new weights using cancelling rows and
negative cycles in difference constraints, then bounded Fourier–Motzkin
elimination. Every successful candidate is serialized and replayed from
scratch. Search cannot rescue a failed check of released evidence.

**An audit exit of zero means the direct subset passed.** Read the open
count. By default, other supported envelopes are decoded only. With a
statement file as an additional argument after the package, the audit checks
the definitions, prelude and toolchain bindings, recomputes each goal digest
and tries to establish the supplied statements by typed evaluation, congruence
and bounded arithmetic. It counts those proofs separately. They do not validate
the original selector derivations. The observer still
uses Rust to regenerate Core and Ukehi goals and to lower them to graphs.
The Makoto audit trusts the graph inputs. It cannot establish their
correspondence to source, interpret policy, verify a signature or
reproduce the production executable. Use `kamotsu verify` for a release.

### Individual arithmetic tools

These commands use standard input. The first three lines of a proof
packet are the expected base and goal (each `sha256:` plus 64 lowercase
hex digits), and the obligation ID. End each line with LF.

| Tool | Input following the three lines | Result |
| --- | --- | --- |
| `makoto-prove` | Compact graph | Serialized direct witness, or nonzero exit and no witness |
| `makoto-direct` | One evidence line, then the graph | Replay status |
| `makoto-replay` | One evidence line, then one matrix per line | Replay status |

`makoto-graph` takes only the compact graph and emits matrices.
[The graph module](tools/branches.mkt) specifies node and root records.
Each matrix starts with the column count, then signed cells in row order,
constant first. A cell consists of sign, low word and high word. All words
are comma-separated canonical unsigned decimals. Proof search is bounded
and incomplete. See the [producer tests](prove-test.sh) for packets and
open cases. These tools use the production kernel with only its empty
entry point removed during assembly.

## Start from the production compiler

`sh selfhost/bootstrap.sh --from-kamotsu` builds the first executable
using the installed tool. `KAMOTSU` selects a specific executable.
`sh selfhost/bootstrap.sh --qualify` additionally runs interpreter and
checked native examples, a local unreviewed release, independent verification
with the package policy, a locked rebuild, the Makoto integrity check and
strict source regeneration with direct witness replay.
It compares executable and Ofuda bytes in a disposable package. Keep the
installed compiler unchanged throughout.

For a separate interoperability test, run `sh selfhost/reproof-test.sh
PACKAGE GRAPH_JSONL` on a frozen seed release. The Makoto producer reads
only the Ofuda and graph export. The test assembles a disposable copy
with every direct witness replaced, retaining the released evidence for
other rules. The production verifier checks that copy against the package.
Use the third argument `seed_package` for the driver release.

This S0 qualification covers the compiler package in `src`. The
[driver qualification](maintainer/package.sh) separately seals and
checks the local package manager, including the same compiler sources.
Use `sh selfhost/maintainer/package.sh selfhost NEW_DIRECTORY` in a
frozen checkout. The verifier tools and self-compiled executables lie
outside both releases' source proofs. See the repository's
[qualification measurements](../docs/native-proof-tasks.md#makoto-bootstrap-compiler)
for the Rust observer command, remaining proof work and library gaps.

The repository also contains maintainer tools. To refresh a qualification,
run `sh selfhost/maintainer/qualification.sh PACKAGE ARTIFACT_NAME OFUDA_ID`
on an independently verified, immutable release and compare its output
with the corresponding pin file. `makoto-derive inventory INPUT` emits the
binary statement list from a framed input after establishing the generated
claims. This intermediate list alone cannot show that the translation is
complete. The qualification command binds it to the authenticated release,
checks strict source derivation, replays the supported witness families and
verifies the offline framed input. Pass a fourth argument to compare an
independent reference list byte for byte as well. The
[task list](../docs/native-proof-tasks.md#makoto-bootstrap-compiler) gives
the observer commands. Use `sh selfhost/maintainer/verifier.sh TOOL selfhost NEW_DIRECTORY`
for separate production release checks of `claims`, `examples` or `audit`.

`sh selfhost/maintainer/libraries.sh` measures all local library packages.
It writes a tab-separated result for each root, reports the first failing
stage and exits unsuccessfully if any package failed. Supply package paths
as arguments to select a different corpus. The script creates temporary
locks, resolves exact inputs, and compiles and links in both modes.
Successful linking still leaves proof and conformance checks to run.

`sh selfhost/maintainer/arithmetic.sh target/selfhost/makoto-seed NEW_DIRECTORY`
qualifies the direct checker and producer with an annotated copy of the
kernel in a disposable S0 package. It checks source digests and removes
the additional proof clauses to recover the exact original. The bootstrap builds `makoto-audit` with
the same [arithmetic annotations](audit-kernel.sh) in a temporary copy.
Both digests and recovery of the original source are checked before use.
The other bootstrap tools use the unannotated kernel. The checked compiler enforces the
recursive `expand` measure in the arithmetic companion.
`sh selfhost/maintainer/lift-loans.sh target/selfhost/makoto-seed NEW_DIRECTORY`
builds a Makoto transformer that sequences selected mutable calls while
preserving short-circuit behavior. Set `KAMOTSU` to also test its output
and measure the transformer's obligations with the production compiler.
