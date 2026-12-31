# S1 restoration of multiple borrowed regions

Run the standalone audit from the repository root with the
[main audit prerequisites](README.md), Lean 4.30.0 and one frozen compiler.

```sh
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=2
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
bash formal/lean/audit/S1/nested_loans.sh --regions --release --jobs 1 \
  --kamotsu "$KAMOTSU"
```

The audit checks 36 modules in a fresh directory, including nine new
proof modules and two generated modules. It replays each with
`leanchecker` and checks the transitive assumptions of 96 conclusions.
Omitting `--kamotsu` skips native coverage, release, verification and
locked rebuilds. It still runs the Rust observer and Lean proofs.

The [Makoto observer](nested_loan/observer/src/main.mkt) makes all six
source variants, checks the [reviewed inventory hashes](nested_loan/observer/regions.json),
binds them to the observed Core bytes, selects the exact vector-slice
profile and emits both Lean modules. Its host builds it with a Kamotsu
from this checkout. Set `S1_LOAN_OBSERVER` to an absolute path to reuse
a matching `s1_loans` executable. The compiler supplied to `--kamotsu`
is copied and checked independently during release qualification.

## General result

[Replies.finish](LoanReplies.lean) starts from a successful ordinary
[call preparation](MixedAdapter.lean). Exclusive loans can address any
number of array and vector roots. Each is a single index without a
slice conversion, or a terminal half-open range. Shared loans can occur
anywhere in the list. For each exclusive formal the callee must return a
readable value. Range formals must return an array of the same length
as the array received on entry. There is no callee obligation for
shared formals.

Under these conditions, **every permutation of the loans restores the
same complete caller frame**, including the optional result slot. At
the point immediately before result placement, re-reading each exclusive
loan yields the corresponding callee output. The proof allows empty
ranges and arbitrary payloads. It does not require the callee to supply
a trace of writes or proof of the caller's index calculations.

1. [LoanRegions](LoanRegions.lean) describes each returned value and its
   covered indices. Its frame relation preserves array and vector lengths,
   vector capacities and all scalar slots.
2. [LoanReplies](LoanReplies.lean) constructs the records from the checked
   entry and the local reply conditions. [LoanWrites](LoanWrites.lean)
   derives endpoint validity and disjointness from actual reads and
   separation checks. It proves that each write installs the specified
   elements and leaves every outside element unchanged.
3. [LoanBatch](LoanBatch.lean) proves that the resulting frame is unique
   and independent of restoration order. It also covers `Site.resume`
   with an optional destination. [LoanReadback](LoanReadback.lean) proves
   the result for subsequent reads. [LoanAdapter](LoanAdapter.lean)
   composes this with argument staging, including moves.
4. [LoanCore](LoanCore.lean) decodes a straight-line caller followed by
   a single ordinary call, a straight-line helper, and unit returns. Its
   general confluence theorem assumes successful caller setup, helper
   execution and the local reply conditions.

[Controls](LoanControls.lean) reject short and long replacements,
a missing result, a changed endpoint and duplicate ranges. Other checks
cover a vector with spare capacity, an empty slice at the end and a
shared argument with arbitrary output.

## Production checks

The [fixture](loan/main.mkt) lends two mutable slices, two mutable
elements and a shared slice. The helper copies the first shared byte
into the first mutable slice and makes three other assignments. The
second root is a six-element vector. The second version substitutes a
fixed array and removes the explicit length precondition. The checked
calls have the same instruction sequence.

| Second root | Core bytes | Core SHA-256 |
| --- | ---: | --- |
| Fixed array | 9,061 | `2033f10878427d38f51b89688da243d09762ee78cfde02e197f5701544a9fa7d` |
| Vector | 9,498 | `f97f007dfe69710920b5cf83f3da0997cd8ca4320290ada553bc3909d8212230` |

For each version the [observer](observers/production.mkt) exports the checked
Core, raw rule-2 terms, statements and goal identities for the baseline
and two source edits. The audit pins all six inventories. Lean checks
the full canonical Core bytes, the caller's argument modes and local
types, the call plan, and the projected instructions. For arbitrary
six-byte inputs `p` and `q` and every amount of spare vector capacity,
the [execution proof](LoanExample.lean) obtains the following results
for any restoration order.

```text
p' = [p[3], p[1], 9, p[3], p[4], p[5]]
q' = [q[0], q[1], 8, q[3], q[4], 10]
```

The audit separately proves all 18 original statements for each
baseline, comprising 11 bounds checks, four separation checks and
three preconditions. With Lean hidden from the compiler and the
evidence cache disabled, it compares all ordered coverage identities
and requires 18 accepted receipts per version. It checks independent
verification, an empty assumption ledger and a byte-identical locked
rebuild, including witnesses. Only the vector version selects
[`makoto-linear/4-vector-slice/1`](../../../../kotowari/A3-native-linear.md)
at `main::fan#s5.precondition.2`. The earlier compiler left this
obligation open. The [sufficiency proof](../NativeProof/VectorSlice.lean)
requires all three endpoint conditions on the original sequence.

Two edits apply to each version. Lending `q[3]` in place of `q[5]`
overlaps `q[2..4]` and fails preparation. Lending `p[0..0]` in place of
`p[0..2]` permits preparation but fails the helper's first bounds check.
Lean proves the negation of each offending original statement. The
release must refuse exactly `main::fan#s5.disjoint.3` or
`main::fan#s5.precondition.1`, respectively, without publishing an artifact.

## Where the vector bounds come from

The seventeenth of the 18 emitted rows is the second helper
precondition. Its native translation is `bounds`. The single coefficient
`-1` and multiplier `1` check a fixed contradiction only after successful
interval inference. Three unmodified premises of the original statement
justify the three required inequalities.

| Check | Premises used |
| --- | --- |
| `0 ≤ t2_0` | H10 sets the lower endpoint to 2. |
| `t2_0 < t3_0` | H10 and H12 set the endpoints to 2 and 4. |
| `t3_0 ≤ len x0_q.elems` | H12 sets the upper endpoint to 4 and H3 fixes the element count at 6. |

The [interval proof](../NativeProof/VectorSliceBounds.lean) starts with
unknown intervals for the two endpoints and the element count. It
propagates these three equalities, checks each comparison separately,
and applies the interval soundness theorem to the same values. It needs
neither the capacity nor the other 24 premises. In this reduced set,
dropping any equality leaves an unproved bound. Using 2 for both
endpoints fails the strict comparison.

After building the NativeProof modules, run these additional checks
from the repository root.

```sh
bash formal/lean/audit/NativeProof/lowering.sh vector_slice --mutations
bash formal/lean/audit/NativeProof/vector_slice_receipt.sh \
  --kamotsu target/makoto/bin/kamotsu
```

The [receipt check](../NativeProof/vector_slice_receipt.sh) builds a
fresh package or accepts `--package PATH` to recheck an existing vector
release. It compares the selected raw premises and claim against the
observed Ukehi terms, recomputes all 18 goal identities and checks the
ordered base and Ofuda evidence hashes. Lean decodes the actual receipt,
selects the prepared vector profile, establishes the bounds before
replaying the constant matrix through the pinned arithmetic Core, and
uses the three premises in the original quantified statement. Controls
cover missing length, an empty slice, a changed ID and a trailing byte.
This is an independent sufficient derivation for the released claim.
It does not establish that every internal step of Rust interval
inference follows this derivation.

## Scope

The general theorem concerns the Lean call and frame semantics. The
two concrete helper proofs discharge the entry and reply obligations
for these bodies. The empty `main` in the fixture does not execute the
helper. The Rust frontend, validator, observer and Ukehi construction
remain trusted. The measured releases use the trusted native rebuild
recipe. These checks do not establish arbitrary Rust interpreter or
machine-code correspondence, generation of the 18 obligations for all
programs, type preservation of arbitrary callee results, or a theorem
for nested mutable projection paths.
