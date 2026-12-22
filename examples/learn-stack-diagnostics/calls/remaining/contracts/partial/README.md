# Incremental evidence for grouped stack obligations

[`provision::assess`](src/provision.spec.mkt) accepts a sparse list of
proposed [provider receipts](../README.md). It returns the number of
open transfers or opaque bodies and the number of distinct requests
they still need. Each receipt can discharge a whole group. A malformed
program, insufficient credit or missing receipt leaves that group's
records open. The function rebuilds its decisions from the supplied
bank on each call.

**No authenticated receipts for the 1,635 requests are supplied.**
On the checked [original table](../../README.md), the empty bank
therefore leaves all 3,715 outstanding records open. The 346 previously
paid transfers stay outside the incremental counts. The portable
examples and benchmark use synthetic programs and bindings.

For externally attested provider programs,
[`attest::assess`](auth/README.md) authenticates the entire packet
before partial admission. [`complete::check`](auth/closed/README.md)
requires complete coverage, including all aliases, plus the
externally expected numbers of groups and uses.

## API and result

```makoto
let report = provision::assess(
    &ports, &keys, &pick, &entries, &labels, &terms, known, room,
    &bank, &code, &depth, &mut work, true,
);
```

Use the same first eight arguments as [`provider::check`](../src/provider.spec.mkt).
The original inventory, key authentication, saturation proof and
incoming bounds are prerequisites. Supply the original projection's
local peak check separately. Give `work` one `usize` per port.
The array used by `terms::solve` can be reused with its existing
contents. `true` selects the forward merge. `false` selects a fresh
search at each representative.

**Check `report.ok` before reading counts or work.** It means the
accounting succeeded. A successful report may still have open groups.
The following counts partition the original unpaid requests and uses.

| Field | Meaning |
| --- | --- |
| `open` | Unpaid records still lacking a checked provider |
| `groups` | Representatives of those open records |
| `covered` | Originally unpaid records with admitted providers |
| `admitted` | Distinct representatives of those covered records |

A nonempty bank must be ordered by nondecreasing `head`. A decrease
invalidates the whole report. Repeated values in this order are
adjacent and the entire repeated group remains open. A receipt must
match the original head, key, owner, slot, kind and depth. Entries for
absent or already paid heads confer no credit. Invalid original terms,
bad port shapes, an undersized or oversized workspace, `known > room`
or reserved `usize::MAX` room yield `ok = false`.

For each originally unpaid record `i`, take `h = terms[i].head`.
If `work[h] == usize::MAX`, the whole group remains open. Otherwise
`bank[work[h]]` is its admitted receipt. Only consult the workspace
at heads. Previously paid records have `terms[i].head == usize::MAX`.
When no requests remain and the bank contains exactly the required
receipts, the same workspace can serve as the index for the
[whole-bank checker](../README.md). That checker additionally rejects
extraneous receipts.

## Proof and limits

The implementation replays `terms::check`, checks caller compatibility
and validates each selected receipt against its representative.
The [proofs](src/provision.proof.mkt) connect the table to the
existing [provider prefix theorem](../src/provider.proof.mkt).

1. `allow` checks the exact binding, `need <= credit` and
   `keep + peak <= room` using a checked difference. It accepts
   only isolated entries from the sorted bank.
2. `replay` invokes the existing `provider::check` on a singleton
   view to verify program closure, all local edges, byte accesses
   and legal returns. That view addresses its only owner and head
   at zero. `rename` transports the sealed-program fact to the
   original receipt. Accounting always uses the original binding
   and bounds. No stack allowance is taken from the singleton.
3. `alias` and `protect` imply that every covered use, including
   non-head records, has a sealed program with the matching key,
   sufficient incoming bytes, a compatible return convention and
   a peak fitting the actual caller bound. Apply `provider::prefix`
   and `provider::compose` to any finite execution prefix of that
   program, including any number of loop traversals.
4. `accounted` states all four exact cardinalities as recursive sums
   over the final workspace. `absent` forces the sentinel for any
   particular head missing from the entire bank. `open_use` then
   classifies every one of its uses as open, and the head itself
   counts as an open group. `positive` proves that each such
   contribution forces a positive residual count.

The counts describe this checker's decisions, with no claim that
every possible provider proof fits the chosen representation. A
contract still needs independent authentication and evidence that
it covers all matching callers, including transitive work and any
reentry. The checker cannot derive an implementation or a deployment
guarantee from a matching numerical key.

## Example and tests

The [worked example](src/provision.mkt) starts with two calls to the
same destination, a suspended exit, an opaque entry and a previously
paid call. The shared program grows by 40 bytes, uses eight bytes
of caller credit, restores the stack and returns. The suspended exit
uses a non-returning loop. The opaque entry has its own receipt.

| Bank | Open uses | Open groups | Covered uses | Admitted groups |
| --- | ---: | ---: | ---: | ---: |
| Empty | 4 | 3 | 0 | 0 |
| Shared destination only | 2 | 2 | 2 | 1 |
| Exit and opaque entry only | 2 | 1 | 2 | 2 |
| All three valid | 0 | 0 | 4 | 3 |
| All three, illegal return at exit | 1 | 1 | 3 | 2 |
| Exit and shared program corrupt | 3 | 2 | 1 | 1 |

Both modes test these transitions using the same workspace across
calls. Additional cases cover duplicate and out-of-order receipts,
a changed key, a ninth required incoming byte, a one-byte budget
shortfall, an external call, a short depth array, a short workspace
and an inconsistent original table. The fully accepted case also
runs the whole-bank checker.

## Native benchmark

The [driver](bench/src/main.mkt) uses 1,024 records and 512 heads,
each with two callers. One-instruction providers alternate between
valid programs and a case where odd heads exceed their credit. Every
iteration checks all four counts, the success flag and every head's
receipt index against independently computed expected results.
The timer includes setup once per batch. Each launch alternates the
order of the two schedules across six pairs per case. Output columns
are case, pair, restart and merge round counts, then restart and
merge milliseconds.

For `N` records, `H` heads, `B` bank entries and `L` total steps in
programs replayed, restarting lookup costs up to `O(N + H*B + L)`.
The forward merge costs `O(N + B + L)` and uses one cursor in addition
to the output array. In the half-bank case, the cursor advances 255
times instead of 32,640. In the full-bank case the counts are 511
and 130,816. The empty-bank control advances neither cursor.

Nine arm64 release launches after the locked rebuild gave 54 pairs
per case. Times are median µs per assessment including the per-head
result checks. Each elapsed time was normalized by its own batch
size. Speedup is the median of the within-pair ratios.

| Case | Bank | Restart µs | Merge µs | Paired speedup | Merge faster |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | Empty | 49.6 | 23.2 | 0.96× | 25/54 |
| 1 | Half | 161.1 | 48.8 | 2.53× | 43/54 |
| 2 | Full | 644.5 | 49.8 | 7.11× | 48/54 |

All 162 pairs passed every decision check. The host was heavily
contended. The empty control had two ties and pair ratios ranging
from 0.04× to 34.62× with no lookup savings. The separate time medians
can differ considerably from the paired comparison. Treat the speedups
as workload-specific. Three pilot launches during qualification also
passed every check. Their median ratios were 0.70×, 5.78× and 9.61×.

## Reproduce

From the repository root, use the pinned Makoto 0.2 tools on the path.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
rel=remaining/contracts/partial
for d in . strict downstream closure remaining remaining/contracts "$rel" "$rel/bench"
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
p="$out/$rel"
b="$p/bench"
for q in "$p" "$b"
do
    kamotsu --package "$q" fmt --check
    kamotsu --package "$q" test --native --sanitize \
        --coverage-report "$q/lines.info" > "$q/test.log" 2>&1
    cat "$q/test.log"
    if grep -q 'result differs' "$q/test.log" ||
        grep 'Interpreter .*contract admits' "$q/test.log" | grep -v 'observed the same outcome'
    then
        exit 1
    fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/partialbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/$rel/bench" verify --policy "$out/timer.toml" \
    --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3 4 5 6 7 8 9
do
    "$bin" > "$out/run$i"
done
```

## Qualification

The library replayed all 3,686 native proof goals with no cache hits.
All 104 examples, including dependencies, agreed across the interpreter,
checked native, ASan and TSan. Interpreter coverage reached 182/201
executable library lines. In a disposable copy, counting only heads
even for the use total left one of ten `tally` goals open. Removing
the key comparison left one of 14 `allow` goals open. These mutation
checks record failed replays.

The driver replayed all 3,747 proof goals. Its 108 examples agreed in
the same four modes, with 55/95 driver lines covered by the interpreter.
Across both packages, every admitted outcome matched the observed
result. The locked rebuild reproduced the executable and Ofuda byte
for byte. Independent verification against the live sources regenerated
and replayed all 3,747 evidence objects with no cache or search and
rebuilt the same executable. This is an unreviewed stage S0 rehearsal
under the trusted back end, runtime and assumptions in the Ofuda.
