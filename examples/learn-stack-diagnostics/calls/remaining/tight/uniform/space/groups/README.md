# Separate peak and room for every supplied group

[`groups::inspect`](src/groups.spec.mkt) fills one
[`space::Report`](../src/space.spec.mkt) per group. It computes the
largest peak, the smallest provider-entry room, and the largest
positive shortfall using the room of **the same case** as the peak.
The report also identifies the cases attaining those extrema.
A successful scan can report a positive shortfall.

The checker uses finite input histories. No provider measurements
or guarantees about a particular system are included.

## Inputs

Fix the group IDs in strictly increasing order in `expected`.
Supply one `Span` per ID and one `Report` slot per span. Each span
gives the matching group ID, the exclusive end of the group's case
rows and the exclusive end of its trace samples. Both ends count
from the start of the whole batch. Each range begins at the previous
end or zero for the first range. Both ranges must be nonempty and
the final ends must consume the entire batch.

Supply the ordered case IDs in `ids` and the corresponding records
in `c`. For each group, `Case.end` and `Case.at` count from the
start of **that group's trace**. Case and sample ranges must satisfy
the [single-report rules](../README.md#exact-extrema-on-supplied-cases).
Returned case indices `high`, `low` and `worst` are also group-local.
Discard all outputs on failure. An earlier slot may already contain
a report when a later group fails validation.

## Two groups

The [executable example](src/groups.mkt) calls
`inspect(&expected, &spans, &ids, &c, &t, &mut out, 1, 0)` with
`expected = [5, 7]`, `ids = [21, 22, 23]` and
`t = [0, 96, 0, 0, 24, 0, 0, 80, 0]`.

| Group ID | Cumulative ends (rows, samples) | Case IDs | Local (end, at) | Entry room |
| ---: | --- | --- | --- | --- |
| 5 | (2, 6) | 21, 22 | (3, 1), (6, 4) | 96, 32 |
| 7 | (3, 9) | 23 | (3, 1) | 64 |

Group 5 has peak 96, minimum room 32 and no shortfall. The
96-byte peak fits its own case and case 22 uses only 24 bytes.
Group 7 has peak 80 and room 64. Its 16-byte shortfall occurs
at local case zero, local sample one, global sample seven.

## Proof and evidence boundary

For an arbitrary group `g` and local case `q`, success implies
`matched` at `out[g]` when `g` is in range. This includes
`space::exact` on the precise subranges of IDs, cases and samples
with query `q`. The last two arguments are erased proof inputs.
They do not limit the scan to one case or group. The loop proves
the entire partition is consumed. The [proofs](src/groups.proof.mkt)
preserve earlier answers on each store and carry the exactness
claim from borrowed slices to the corresponding logical ranges.

The native proof profile represents a borrowed slice and a logical
`Seq.subrange` differently. The implementation checks the lengths
and entries of those slices explicitly before calling `space::inspect`.
The total cost is linear in groups, cases and samples. The scanner
uses constant auxiliary storage and makes no heap allocations.

The caller must authenticate the expected group list, case IDs and
their assignment to groups, establish that the partition covers all
relevant executions, and justify the capacity, occupancy, reserve
and complete trace for each case. A gap omitted from both the input
and its reference data cannot be detected here. The
[underlying assumptions](../README.md#evidence-boundary) still apply.
The [native driver](bench/README.md) uses synthetic cases matching
the aggregate counts of 1,635 groups and 3,715 uses.

## Qualification

Native `makoto-linear/4` replay accepted all 428 obligations.
The interpreter, native build, ASan and TSan agreed on all ten
tests and examples, including the dependency. The malformed-input
example checks sixteen cases, including duplicate or reversed
groups, empty spans, altered local offsets, missing records and
trailing data. Interpreter coverage was 121/122 executable lines.
The remaining line is the test's early return on unexpected success.

Three independent mutations in temporary copies left these goals
open for `groups::inspect` under `K0201`.

| Mutation | Open goals | Failed check |
| --- | ---: | --- |
| Ignore trailing trace samples | 1/55 | Final sample boundary |
| Always write slot zero | 1/55 | Preservation of earlier group results |
| Omit strict ID order | 1/52 | Group order in `describe` |

## Reproduce

From the repository root with the pinned Makoto 0.2 tools, stage
only the two standalone libraries.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
s=examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space
for d in . groups
do
    mkdir -p "$out/space/$d"
    cp -R "$s/$d/src" "$s/$d/Kamotsu.toml" "$out/space/$d/"
done
g="$out/space/groups"
kamotsu --package "$g" fmt --check
kamotsu --package "$g" test --native --sanitize --coverage-report "$out/groups.info" > "$out/groups.log" 2>&1 || { cat "$out/groups.log"; exit 1; }
cat "$out/groups.log"
if grep -q 'result differs' "$out/groups.log"; then exit 1; fi
```
