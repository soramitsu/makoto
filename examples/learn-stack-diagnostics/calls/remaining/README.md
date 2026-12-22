# Sharing evidence for the remaining stack obligations

The [previous proof](../closure/README.md) exhausted the eligible
providers in the four-layer projection. This package checks what
additional evidence would cover every residual record and how much
caller credit and retained stack that evidence must account for.

| Pinned four-layer projection | Count |
| --- | ---: |
| Records with a previously certified provider | 346 |
| Unresolved transfers and opaque bodies | 3,705 + 10 |
| Records with an eligible immediate destination key | 2,682 |
| Groups for those destinations | 602 |
| Records retained individually without a usable key | 1,033 |
| Total independent requirements in this representation | **1,635** |

There are 2,080 fewer separate requests for evidence. **All 3,715
records are still open**. Sharing is conditional on proving a single
contract valid for every use of a destination. A record without a
usable key cannot share evidence through this rule. The grouping makes
no claim about which branches are feasible or which callbacks execute.

The [extrema proof](tight/README.md) makes the two numerical limits
exact by checking witnesses in the input. The [provider proof](contracts/README.md)
checks a proposed implementation in the portable instruction model.
The integrated driver applies both to this inventory and treats
missing evidence as a failed admission.

## Meaning of a requirement

Start from the checked original inventory, immutable keys and the
accepted `saturate::solve` result. Use `frontier::trace` to compute
each original body's maximum incoming displacement including the
admission charge. The [driver](../bench/src/main.mkt) passes those
same slices to `terms::solve`. A failed solve returns `usize::MAX`.
The function never grants an unverified transfer a zero-cost provider.

For a paid transfer, `known` includes the incoming displacement,
the owner's retained depth and the closed provider peak. For an
unpaid transfer the output points directly to a representative.
That representative's `credit` is the least local depth available
to a common provider. Its `keep` bounds the greatest incoming
displacement plus local depth at any use. The two extrema need not
come from the same job. The checker permits a smaller credit or
larger keep, both of which strengthen the required contract.

A shared target must have the same immutable key and a permitted
return convention. A provider contract must apply to all matched
caller states, including any transitive work and restoration behavior.
If a provider requires at most `credit` incoming bytes and has a
verified peak `P`, then `keep + P <= room` suffices for every covered
use. The [bound lemma](src/terms.proof.mkt) proves that implication.
The [checker](src/terms.mkt) checks the full-key relation, credit and
retained charge for each original record. It rejects overflow and
unjustified links to a different representative.

For the pinned image, each of the following maxima was 1,488 bytes
relative to the diagnostic caller origin used by `frontier::trace`.

* Known local stack, including all original links.
* Stack at transfers with checked closed providers, including the provider.
* Retained displacement at the remaining transfers, excluding the provider.

With verified additional bounds `P[h]` at each representative `h`,
the resulting bound is `max(1488, max_h(keep[h] + P[h]))` bytes.
This origin differs from the [earlier calculation below the first call](../downstream/README.md).
The enclosing caller reserve, runtime capacity and reentry limits
remain separate. The `independent` lemma constructs, for any proposed
room, a balanced abstract continuation exceeding it. This explains
why a bound cannot follow from balance alone. It says nothing about
whether the live kernel executes that continuation.

## Example and tests

The portable [sample](src/terms.mkt) has two uses of the same body
with 96 and 8 bytes already held by their ancestors. The calls retain
24 and 8 additional bytes. The combined requirement has `keep = 120`
and `credit = 8`. A universal provider needing 8 bytes and peaking at
40 bytes fits a 160-byte budget for those uses. A requirement for
9 incoming bytes would be too strong for the second caller. A separate
paid transfer in this example needs 176 bytes in total.

Both schedules test a colliding key, an opaque body, a non-restored
transfer and a paid call. The checker rejects incorrect credit,
underestimated displacement, a changed key and a short known bound.
Letting a representative require more credit than a nonzero caller
had available left one of 26 `terms::one` goals open in a disposable
copy. All 2,938 library goals including dependencies replayed.
The 95 examples agreed across the interpreter, checked native, ASan
and TSan. Interpreter coverage reached 108/116 executable lines.

## Native benchmark

The `requirements` output gives residual records, representatives,
individual records without usable keys, then the three byte maxima
above. All four launches printed `3715 1635 1033 1488 1488 1488`.
No destination identities are printed. The driver compares every
output field of a scan and an open-addressed index before timing.
The `terms` batches include 32 complete groupings and rechecks. At
the median the scan took 443.5 ms and the index took 1 ms. The index
won 32 of 32 pairs. The range was 182–630 ms for the scan and 0–58 ms
for the index on this contended host. A zero means both clock readings
were within a single millisecond. See [all commands](../README.md#reproduce).
