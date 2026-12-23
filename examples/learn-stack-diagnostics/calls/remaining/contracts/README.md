# Checking grouped provider contracts

[The original requirement table](../README.md) has 3,715 open records
grouped into 1,635 requests. This package checks a proposed set of
**abstract provider programs** against such a table. There is no
authenticated program bank for those 1,635 requests. The empty bank
fails for any unresolved use, regardless of room. All those records
remain open. The positive examples here use portable synthetic data.

For a bank that covers only some requests, [`provision::assess`](partial/README.md)
checks each group independently. It counts open groups and open
records separately, so shared requests are charged only once.

## What a successful check means

Pass the same `p, keys, pick, a, w, t, known` values as for
[`terms::check`](../src/terms.spec.mkt), followed by `room, index,
bank, code, depth, fast` to [`provider::check`](src/provider.spec.mkt).
Require a true result. Use the checked original projection and keys,
accepted saturation result, and incoming bounds from `frontier::trace`.
Check the original local peak against the same room separately.
The checker replays `terms::check` and covers every paid transfer
within `known <= room`. The sentinel `usize::MAX` is invalid for either
bound.

For every unpaid use `i`, `h = t[i].head` names its representative.
`index[h]` selects a [receipt](src/provider.spec.mkt) in the compact
bank. Other index entries are unused. No receipt can be duplicated,
omitted, bound to a paid record or substituted at a different head.
Each binds the full representative identity (head, key, owner, slot,
kind and local depth). Shared uses must have the same key and a
compatible return convention. The original grouping keeps opaque
bodies and unkeyed destinations individual. Each receipt must meet

```text
need <= t[h].credit
t[h].keep + peak <= room
```

`need` bounds the number of incoming frame bytes used by the
provider and `peak` bounds its additional stack. The checker
also validates these obligations at each actual caller, including
the maximum incoming displacement. It uses checked differences to
avoid accepting a bound by overflow.

`first` and `len` select a nonempty segment in parallel arrays of
[`span::Step`](../../src/span.spec.mkt) and pre-instruction depths.
PCs in each segment are local, even when `first` is nonzero. The
entry label must be zero. Every labeled row must be an ordinary
instruction, local jump, conditional branch, grow, shrink or return.
Both branch outcomes and every fallthrough must remain in the segment
and have the exact resulting depth. Padding marked `usize::MAX` cannot
be reached from a labeled row. A reachable call or external exit is
rejected. The supplied projection must already account for all
transitive work. A return requires zero depth and a caller that
permits a return. A closed loop may run indefinitely.

The [proofs](src/provider.proof.mkt) separate the following claims.

* `unique` and `extract` give one checked contract per head and an
  applicable, sealed program for each use, including aliases.
* `prefix` proves by induction over arbitrary finite executions that
  the last PC stays in bounds, its actual depth equals its label and
  its instruction is safe. The premises give local edges and stack
  changes, with no bound on loop traversals.
* `compose` covers any incoming depth up to the owner's checked
  maximum. Both adjacent stack positions fit. The modeled access
  extent above the lower stack pointer stays inside the local
  reservation and credited caller bytes. A return restores the
  provider's entry depth and respects the caller convention.
* `absent` and `missing` exclude an empty bank or a missing or
  misdirected receipt from a successful result for an unresolved
  use. The earlier [`terms::independent`](../src/terms.proof.mkt)
  gives balanced abstract continuations exceeding any proposed room
  when the provider has no established bound.

These are conditional results. The producer must authenticate the
inventory, keys and code and show that the projection covers every
possible continuation for every matching caller state. The model
assumes the cited incoming bytes are available for the modeled
accesses. Data integrity, termination, register preservation, real
runtime capacity, reentry outside the model and accuracy of the
projection require independent evidence.

## Worked example and regression checks

[`sample`](src/provider.mkt) uses two callers with 96 and 8 incoming
bytes and 24 and 8 local bytes. Their common destination gets
`keep = 120` and `credit = 8`. The provider grows by 40 bytes,
branches back or falls through, shrinks by 40 and returns. A
48-byte extent at depth 40 uses exactly eight incoming bytes.
The pair fits 160 bytes and rejects 159. The larger table also
covers a suspended exit using a closed non-returning loop, an
opaque body using a separate return, and a paid call that raises
the budget to 176 bytes.

Both schedules reject missing and duplicate receipts, changed
caller identity or key, inadequate credit, short bounds and
a return through a suspended exit. `adversarial` checks branch
targets, label inconsistencies, reachable padding, out-of-range
arithmetic, excessive accesses, calls and exits, unmatched
returns and fallthrough beyond a segment. Unreachable padding
is accepted.

## Native benchmark

The [driver](bench/src/main.mkt) compares replay per use
(`fast = false`) with replay once per representative (`fast = true`).
Both modes recheck the table and every caller. The optimized path
uses constant extra space and time linear in records plus the sum
of segment lengths over receipts. The reference adds another
segment replay per alias. There is no persistent cache.

Each batch has 128 uses and 1, 16 or 128 groups. The segments share
a 64-instruction shape. One in 16 checks changes the final return
to access a ninth incoming byte. Each call must give the expected
decision or the run fails. Batches alternate the order of the two
modes. Output columns give group count, pair, reference and optimized
round counts, then reference and optimized elapsed milliseconds.
Batches include initialization once. The optimized batches are longer
when a shared receipt avoids many replays. Normalize by each batch's
own round count. The reference performs 8,192 row checks per accepted
round. The optimized path performs exactly 64, 1,024 or 8,192 for 1,
16 or 128 groups. Both still check all 128 original records.

Three arm64 release launches after the rebuild and sanitizer checks
gave 18 alternating pairs per case. Each time is a median in µs per
full table check. Speedup is the median of the within-pair ratios.

| Groups | Per use µs | Per head µs | Paired speedup | Faster pairs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 251.0 | 9.2 | 25.69× | 18/18 |
| 16 | 362.8 | 39.4 | 8.85× | 18/18 |
| 128 | 306.2 | 214.8 | 1.48× | 12/18 |

The 128-group case is a control with no replay savings. Its pair
ratios ranged from 0.28× to 22.35× on this contended host, so the
apparent timing difference there is inconclusive. Every timed
decision matched the expected result. Three additional pilot
launches during the rebuild also passed, with median paired ratios
of 26.98×, 6.95× and 1.03× respectively.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. The copy
keeps generated locks and artifacts outside the checkout.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
rel=remaining/contracts
for d in . strict downstream closure remaining "$rel" "$rel/bench"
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
bin="$b/target/release/contractbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/$rel/bench" verify --policy "$out/timer.toml" \
    --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3
do
    "$bin" > "$out/run$i"
done
```

## Qualification

The library replayed all 3,337 proof goals with no cache hits. All 100
examples including dependencies agreed across the interpreter,
checked native builds, ASan and TSan. Interpreter coverage reached
205/226 executable library lines. In disposable copies, allowing
accesses of up to nine bytes to bypass the credit check left one of
20 `effect` goals open. Removing the transfer slot comparison left one
of 11 `match_head` goals open at the branch limit.

The release driver replayed all 3,380 goals, including dependencies.
All 104 examples agreed across the same four modes. The interpreter
covered 37/72 driver lines. All admitted outcomes in the library and
driver matched the observed results. The locked rebuild reproduced
the executable and Ofuda byte for byte. An independent verifier regenerated all 3,380 goals
from the live source, accepted every evidence object without search
or cache and rebuilt the same executable. This was an unreviewed
stage S0 rehearsal with the trusted back end, runtime and other
assumptions recorded in the Ofuda.
