# Field arithmetic and streaming digests

These are [trial dependencies](../sources.toml) of the client, configuration
reader and peer. To reproduce the component checks, use a C11 compiler, the
Makoto tools and local Git objects for the pinned `blst`, `sha2`,
`curve25519_dalek` and `blake2` libraries. Export each library as the catalog
has it and an `--original` host program with the trial patches. From the
workspace root, with the [toolchain](../README.md#reproduce-the-trials)
already built, run

```sh
set -eu
KAMOTSU=target/makoto/bin/kamotsu
study=libraries/studies/host-callers
work=$(mktemp -d)
python3 -B "$study/export.py" --original iroha "$work/iroha"
sh libraries/studies/proofs.sh "$work/proofs"
for name in blst curve25519_dalek blake2; do
    python3 -B libraries/checkout.py --export-release "$name" "$work/$name"
    sh "$study/fields/check.sh" "$KAMOTSU" "$work/proofs" "$name" "$work/$name" "$work/iroha" --controls --sanitize
done
```

Omit `--sanitize` outside Apple ARM64. The [runner](check.sh) works on
temporary copies, hides Lean and elan and disables the evidence cache.

## Complete sources under a 0.2 consumer

The harness contains an observation of the host clock. This selects the
full machine-word slice bound. An empty 0.2 main would exercise a smaller
domain. Each dependency stays at 0.1 with every public operation and every
original test. The checkout test compares public signatures, struct fields
and test bodies against the pinned originals. Only BLAKE2 adds proof blocks and
loop invariants inside the tests. The [comparison](blake2/original.awk)
removes those annotations before checking the original statements.

| Dependency | Before | Trial | Open assertions | Previously open IDs replayed | Open IDs retired |
| --- | ---: | ---: | ---: | ---: | ---: |
| BLS with SHA-2 | 838/898 | 1,035/1,042 | 7 | 37 | 16 |
| Edwards | 222/259 | 983/987 | 4 | 10 | 23 |
| BLAKE2 | 462/489 | 1,109/1,110 | 1 | 18 | 8 |

The runner checks every remaining assertion ID. It also checks for
previously proved IDs that reopened. The specification functions
`bls_min_pk::initial_roster` and `blake2::initial_stream` each add one
refinement goal for the empty state used in client examples.
The [complete host trials](../README.md#reproduce-the-trials)
have separate source inventories and release gates.

* [BLS](../patches/blst-3a267e71-proofs.patch) represents base-field
  digits with 32 bits and widens before multiply-add. Scalar, expansion
  and grouping helpers check input extents. The public roster keeps its
  64-bit slots. A loaded slot with high bits set now fails before narrowing.
  The remaining assertions concern Frobenius maps, basic field identities
  and the initialized message prefix.
* [Edwards](../patches/curve25519_dalek-d25ceed1-proofs.patch) carries
  alternating 26- and 25-bit digits through wide accumulators. Splitting
  a full word before adding its carry avoids overflow. A recursive digit
  specification and two strict comparisons prove the original
  `canonical_encoding_and_scalar_bounds` assertion. All six public
  operations have contracts and paired examples. The bit and column
  recurrences also prove the full-width reduction and the multiply-add
  boundary assertion. Both `field_boundaries` assertions now replay.
  Four point, encoding and inversion assertions remain open.
* [BLAKE2](../patches/blake2-ec88ab5c-proofs.patch) specifies both
  compression functions, the exact digest of each accepted input or
  prefix, and finalization of a given streaming state. An update that fits
  in an empty or partially filled block now specifies every state word.
  A byte push specifies the new words, byte count and hash state.
  These contracts prove both stream widths across a full block, the
  fork and personalized digests. Of 27 original assertions, only the
  split range comparison remains open. The table counts reused IDs.
  The [statement comparison](blake2/linked.awk) also tracks checks
  that moved past new proof steps.

## Execution and isolated releases

The separate runtime probes execute all 24 test bodies with their original
assertion expressions as Boolean checks. Passing these checks supplies
finite examples only. It leaves all 12 open proof obligations in the three
linked inventories above. The [example run](../diagnostics/examples.mkt) of the
client export executes the BLS and BLAKE2 tests too, with every contract checked.

* The [BLS probe](blst/compare.sh) evaluates 12 conditions across seven
  tests. The isolated library omits only `basic_field_arithmetic`,
  `frobenius_squared_cycles_and_conjugates_the_quadratic_extension` and
  `hash_to_curve_consumes_only_the_initialized_prefix`. It keeps all
  eight public operations, helpers, 16 examples, four fully replayed tests
  and the SHA-2 dependency. The isolated release passes 48 cases and
  replays 1,030 obligations. Its locked rebuild reproduces 1,033 files.
  The [comparison](blst/README.md) checks 40,762 results across public
  verification and private arithmetic.
* The [Edwards comparison](edwards/README.md) evaluates nine conditions in
  seven tests. It compares 2,550 arithmetic outputs to exact integers
  and checks 102 encoding boundaries, 100 known predicate pairs and all 255
  pairs of its reference. No Edwards library release is claimed.
* The [BLAKE2 probe](blake2/runtime.awk) checks 27 assertion sites across
  ten tests and verifies their 946 individual visits. A separate
  [comparison library](blake2/README.md) exposes three fixed-array
  functions through checked output-buffer adapters. The comparison
  includes 17,344 digest results.

For each isolated release the runner requires the same cases in the
interpreter and native runs, exact correspondence of the ordered coverage
and Ofuda inventories, an empty assumption and capability ledger, independent
verification and a byte-identical locked rebuild. These are local,
unreviewed S0 releases. The controls check six BLS, seventeen Edwards and fifteen
BLAKE2 source edits with exact diagnostic and obligation inventories.
Edwards controls run through the full 0.2 consumer. The [evidence
controls](../../zero.sh) zero a witness branch in each release and recompute
the evidence address and Ofuda reference. The changed witness must fail
arithmetic replay.

## Independent integer model

From the workspace root, run this separate maintainer check.

```sh
set -eu
work=$(mktemp -d)
cp libraries/studies/host-callers/fields/FieldDigits.lean "$work/"
cp libraries/studies/host-callers/fields/Scalar.lean "$work/"
cd formal/lean
toolchain=$(lean --print-prefix)
cd "$work"
export LEAN_PATH="$PWD" PATH="$toolchain/bin:$PATH"
"$toolchain/bin/lean" -DwarningAsError=true -o FieldDigits.olean FieldDigits.lean
"$toolchain/bin/leanchecker" FieldDigits
"$toolchain/bin/lean" -DwarningAsError=true -o Scalar.olean Scalar.lean
"$toolchain/bin/leanchecker" Scalar
```

[FieldDigits.lean](FieldDigits.lean) models the BLS multiply-add, borrow
and Montgomery low-digit cancellation. For Edwards it relates the carry
pass to a mixed-radix integer, accounts for both folds by 19 and the
final conditional subtraction, and checks convolution offsets and a
bound on ten weighted products for normalized inputs. [Scalar.lean](Scalar.lean)
proves reduction modulo the group order by induction over packed
word differences and the input bits. For three 32-byte lists it proves
the exact multiply-add result modulo the order and a zero final carry.
`fold_bytes` derives the middle-byte sum bound and proves that the sum
is 7,650 exactly when all 30 middle bytes are full. The final reduction
of y therefore preserves the sign bit for every 32-byte encoding.
Both models assume the stated widths and digit equations. The connection
to Core, the complete cryptographic algorithms and machine-code timing
remain outside these checks.
