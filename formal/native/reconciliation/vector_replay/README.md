# AdvSIMD selector and trace replay

Run `sh formal/native/reconciliation/vector_replay/test.sh` with Kamotsu,
jq, awk, xxd and shasum installed. An optional argument selects a frozen
binary. The portable fixture covers the full number of selectors,
groups, programs and observations with synthetic register bytes.

The [shared host](../integrated_float_trials.py) accepts `--run-vectors`
for [all three packet commands](../concrete-vector.md). It reads the
authenticated inputs, runs the comparison and proof tools, and passes
binary traces to the linked observers in live mode. It keeps at most
64 programs per comparison batch. The [conversion plans](../vector_elements/README.md)
own the packed register and decoder proofs.

## Inputs and outputs

Pass [the profile](profile.json) as the first argument after each mode.
The executable verifies its SHA-256 digest. The profile fixes the source
names, parent and observer identities, schedule, counts and negative
Lean claims.

* `select PROFILE SELECTION` consumes both arrays from the
  [selector reader](../vector_selectors/README.md). It returns bindings,
  word tags and form inputs on one JSON line followed by 3,420 little-endian
  words in issue order. All 561 bindings remain in the published table.
* `classify PROFILE ROWS CONVERSIONS` joins those form inputs with the
  [conversion reader](../simd_trials/README.md) results. Each row carries
  its element-index flag and conversion class. The 96 accepted forms and
  12 reserved encodings must appear in order.
* `prepare PROFILE ROWS OBSERVATIONS` checks the ten binary groups from
  the [extension reader](../vector_extra/README.md). It preserves the
  accepted and rejected order, compares the four ordinary request lists
  against every admitted non-BF16 selector and checks the separate group
  lengths. The first output line holds selector decisions, accepted pairs
  and group offsets. The remaining bytes describe the trap trials.
* `receipt PROFILE TRACES PARENTS` consumes a stream of one-byte category
  IDs, 64 lowercase hexadecimal trace hashes and count-prefixed programs.
  The parent input holds the build facts and the recorded oracle IDs.
  The reader checks every length and category in the scheduled order.
  It counts one reset per program, returns the report and byte index on
  one JSON line, then emits the exact program bytes.

## Differential comparison

The original and replacement readers agreed on 13 packet files for the
reconstructed dispatch fixture, including all 10,154,860 program bytes,
7,825 trace hashes and the 2,538,715 observations per build represented
by those hashes. Lean 4.30.0 and leanchecker verified the loop module,
including 11 audited declarations. All ten false claims failed. The packed
register and decoder fixtures also produced equal module and table sets
and rejected a changed runtime in each mode.

The local observer binary and hardware output differed from the pinned
digests. Both readers rejected the unaltered capture. For the comparison
only, the fixture restored the recorded fault responses in place of 96
BF16 and 84 I8MM successes. This reproduced the pinned hardware digest.
The local report hash was
`0ead840a05e161edefbaff2d83ff8fdd9e6b6dfb87b79f384091d829185be898`.
Both readers refused to publish it under the original report digest.
Full qualification still requires the matching generated models, link
inputs, processor and packet parents.

A separate Clang/GMP run linked the regenerated observer with the
reconstructed C model `24bc355c…` and the pinned repaired runtime. It
matched 7,821 programs with 2,537,008 snapshots. Zero-based programs 1,
38, 75 and 112 reached an assertion in `zReduce__1` at ADDV selector
`0x0e31b820` (tag 33). The 21, 52, 60 and 58 snapshots emitted before
those exits all matched. The complete [FPToFixed subset](../fixed_closure/README.md)
passed on the same link.
