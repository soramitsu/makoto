# Proving downstream stack bounds with previously checked bodies

The [offline driver](../bench/src/main.mkt) keeps the same pinned
four-layer graph. It can now prove a bound at a transfer where expansion
stopped if a complete proof of the destination already exists elsewhere
in that graph. This pass uses no new body projections and no assumed
provider sizes.

| Four-layer result | Count |
| --- | ---: |
| Jobs and original links | 950 and 1,896 |
| Original unresolved transfers plus opaque bodies | 4,051 + 10 |
| Transfers discharged with a closed provider | **324** |
| Discharged transfers with a nonzero provider peak | 152 |
| Residual transfers plus opaque bodies | **3,727 + 10** |
| Original sites still requiring some further evidence | **32** |

Counts refer to transfer records within the projection. A single
job may supply multiple proofs. An entry with a zero-byte provider
still needs a verified destination. The six previously closed sites
remain closed. All 32 others have unresolved alternatives.

The [subsequent closure pass](../closure/README.md) allows providers
to depend on one another. It discharges 22 more records from this
inventory. The following conditional bound uses the 3,737 remaining
after the first pass.

## Bounds after the first transfer

`suffix::below` calculates a separate `Limit` per site. Its origin is
the point where the first callee starts, excluding the suspended
source frame. This differs from the [root peak](../README.md#following-calls-beyond-the-first-body)
that includes the source. Across the 32 open sites, 28 have a positive
known downstream peak. The maximum known peak is **1,296 bytes** and
the maximum additional stack held before an unresolved handoff is
**1,280 bytes**. The four remaining sites have no positive known
downstream peak in the projection. They still have unknown work.

For a positive bound `F` on the **additional** stack of each remaining
continuation, a common downstream bound for these 32 sites is

```text
max(1296, 1280 + F) bytes
```

The maxima may occur on different paths. Each site also has its own
potentially tighter pair. This expression applies only after the first
transfer. It excludes the suspended source, the admission and all
upstream frames. An unknown first transfer has retained depth zero
from the new origin, so `F` must cover its entire subtree.
`chain::cost(down[i], 0)` requests closure and rejects every one of the
32. The expression supplies no value for `F`. A bound on each remaining
provider, or a proof that it is unreachable, is still necessary.

## How substitution works

1. Verify the existing immutable job and link array, local projections
   and [transfer inventory](../src/frontier.spec.mkt). The file driver
   uses the same immediate destination calculation for an inventoried
   slot as for a link. It never guesses an indirect target. The
   caller must supply authentic keys in exactly the order established
   by `frontier::gather`. A key means a complete body in this image.
2. [`suffix::solve`](src/suffix.mkt) selects only jobs closed in the
   original report. The key must match, the original incoming credit
   must fit in the bytes held now, and the transfer must admit a
   returning provider. Opaque jobs, unknown keys, non-restored exits
   and open providers stay unresolved. A job cannot rely on its own
   newly substituted report. Among eligible jobs the search takes the
   least required credit, breaking ties by first appearance.
3. A replacement contributes the transfer depth **plus the provider's
   entire closed subtree peak** to the local maximum. Unmatched
   transfers contribute to the new held-depth maximum. A separate
   reverse graph solve propagates the updated values. Reserved
   sentinels and arithmetic overflow reject the result.
4. [`suffix::check`](src/suffix.spec.mkt) verifies the old graph, local
   floors, all updated link inequalities and the obligation at every
   supplied port. It also checks sorted inventory order, duplicate
   slots and the presence of every original local held maximum. These
   consistency checks complement the original complete inventory proof.
   A caller cannot substitute an untrusted subset of the ports.
5. For `below`, take a maximum over child subtrees without adding
   the original link's suspended bytes. At a substituted first
   transfer take the provider itself. At an unresolved first transfer
   retain zero bytes and mark the result open. Use the adjusted
   whole-job reports for all later calls.

[`joined`](src/suffix.proof.mkt) combines two applications of
`chain::prefix`, one from the entry to the transfer and another from
the closed provider to an arbitrary active descendant. It bounds the
charge and propagates closure through the latter prefix. `access`
proves that using a certificate checked with less incoming credit
remains sufficient for the modeled read extents. `descendants`,
`known`, `open_first` and `residual` cover the new origin, local peaks
and residual costs. The [file projection and runtime assumptions](../README.md#assumptions-that-remain)
continue to apply. In particular, none of the reported numbers
establishes how much stack is available in a live kernel.

## Example and checks

In the portable [`reuse` example](src/suffix.mkt), one matching job
requires 48 bytes of caller credit. The actual transfer holds only
32 bytes. A second match requires 16 bytes and its closed subtree
peaks at 80 bytes. The substitution therefore proves a 112-byte
whole-job peak and an 80-byte downstream peak. The parent of this
job also has an independent unresolved transfer. Its conditional
report keeps that obligation even after the child closes.

Tests exercise both lookup paths, colliding keys, insufficient credit,
an open provider, an incorrect binding, a one-byte underestimate,
a missing inventory entry, opaque or non-restored transfers, short
scratch space and overflow. A separate mutation that compared caller
credit to the owner's peak instead of the transfer depth left one of
nine `suffix::payment` obligations open.

Use [the reproducible commands](../README.md#reproduce) to run the
portable suite without an image or the optional pinned measurement.
The `downstream` line contains match count, positive matches, residual
obligations, open roots, open roots with positive known downstream
work, maximum known downstream peak and maximum held depth. The
[benchmark](../README.md#native-benchmarks) times both lookup schedules
with independent checks. The executable prints only aggregate results.
