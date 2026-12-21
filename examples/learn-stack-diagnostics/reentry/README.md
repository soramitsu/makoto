# A conditional stack bound through diagnostic reentry

The [parent checker](../README.md) proves a 496-byte charge per
retained diagnostic reentry. Its unrestricted graph admits arbitrarily
many repetitions. This package adds a depth counter and an admission
rule to the same graph. [`nest::safe`](src/nest.proof.mkt) derives
a finite bound for **every matched prefix obeying the rule**, including
prefixes inside nested diagnostics. The caller supplies the initial
counter and the helper's comparison limit, without having to guess the
number of reentries.

The release regression checked all 571 parent rows for slots 24, 25,
43 and 47 separately and together. The control-flow checks establish
where the modeled increment and admission occur. The memory and helper
semantics are assumptions. This remains a conditional result about the
normalized XNU graph.

[Checking diagnostic helpers](../helpers/README.md) adds an explicit
admission path, verifies a shared graph for the remaining supplied
calls and computes the extra stack to reserve. It also checks
recorded helper paths against the counter history.

## Example

Suppose the initial word is zero and the helper limit is four. The
first three visits can admit a further reentry. The fourth can reach
the check but cannot pass it. Reserve space for that final visit too.

```makoto
let n = nest::laps(0, 4);
let exact = nest::fits(0, 4, 64, 32, 2448);
let short = nest::fits(0, 4, 64, 32, 2447);
let unknown = nest::fits(u32::MAX, 4, 64, 32, 2944);
n == 3 && exact && !short && unknown
```

Here 32 bytes are live at entry and 64 is an illustrative independent
allowance for additional work. The numerical inputs are test cases.
`fits` does arithmetic only. For a real application, first validate the
graph and justify the input values and memory contract.

### Derivation

Let `first` be the 32-bit successor of the initial depth, with wrap
from `u32::MAX` to zero. Let `L` be a fixed unsigned 32-bit limit.
The [specification](src/nest.spec.mkt) models a returning check on the
freshly read depth `d`. It excludes equality with `L` and equality or
unsigned excess over the wrapping successor of `L`. The `below` lemma
proves this is equivalent to `d < L && L < u32::MAX`. In particular,
if `L` is the maximum word, the incremented limit is zero and the
check cannot admit a return. No successful reentry can lead to a
second wrap of the depth.

```text
laps = 0                              if L is u32::MAX
laps = max(0, L - first)              otherwise

room >= live + 736 + 128 + 496 * laps + external
```

736 covers the initial parent descent. The 128-byte allowance is for
the depth helper, with the cost of the rest of its subtree charged to
`external`. The expression also covers the other open sites if their
entire active subtrees fit the combined allowance. `fits` requires a
positive external input and rejects unrepresentable charges. The
`universal` lemma proves that `u32::MAX` as the initial counter gives
an upper bound over **all** initial words. This follows because its
first successor is zero. It can also represent an actual known seed.

### How to use the certificate

1. Obtain an unchanged successful `wire::graph` output from the
   [parent](../src/wire.spec.mkt). Call `nest::identity(&p, &mut marks)`
   with one `nest::Mark` per row. Discard the marks on failure.
   `identity` checks the supplied graph and the labels. It does not
   authenticate a caller-supplied image or reconstruct its instructions.
2. The marks describe four phases. Phase 0 precedes the increment.
   Phase 1 follows it. Phase 2 follows a successful check. Phase 3
   is terminal. Increment and admission are attached to normalized
   rows 278 and 379. The retained edge at row 490 starts the next
   dispatch in phase 0. `certify` verifies the parent stack conditions
   and all possible local phase changes, including branch alternatives,
   call targets, saved continuations and the terminal loop.
3. Supply evidence for the memory model below. For recorded prefixes,
   `nest::trace(&p, &marks, &rows, &links, &depths, limit)` checks
   every step. The three history slices have equal, nonzero length.
   `rows` starts at zero. `links` starts at zero and records the index
   immediately after each active call, with the previous link restored
   on return. `depths` records the unsigned counter on arrival at each
   row. The [executable examples](src/nest.mkt) exercise a returning
   child, repeated local branches, a retained call and counter wrap.
4. For a fixed graph and assumptions, use `nest::fits` for each
   caller layout. The proof uses induction over matched histories.
   It restores the caller's phase across a return and charges a
   retained edge only after an admitted check. `finite` bounds the
   number of those edges. `safe` combines the result with
   `spine::allowance` to bound total stack and restore the initial
   displacement at an ordinary root return.

### Proof boundary

The same per-CPU counter must be observed throughout the modeled
chain. Only the marked increment changes it. Ordinary returning calls
must preserve the caller's value. The helper may continue only if its
fresh comparison passes with the stated limit. A nonreturning helper
can be active at the last row without a successful comparison.
The model does not require a diagnostic to terminate.

A sampled trace establishes the facts for that trace only. To apply
the universal result to a live system one must independently establish
that all relevant executions obey these assumptions, including effects
of callbacks, migration, exceptions and concurrent writes. The 128-byte
helper allowance, total open-call costs, correspondence from machine
instructions to memory events and actual stack availability are
external evidence. Hidden reentry inside an opaque call must be
included in its allowance. Without such evidence strict closure stays
open. The parent's unrestricted cycle result still applies.

## Tests and native benchmark

The library replayed 1,451/1,451 obligations. The 44 library and 45
driver examples and tests include dependencies. All agreed in the
interpreter, checked native, ASan and TSan runs. Portable coverage
was 133/155 library lines and 40/171 driver lines. The driver exercises
the file-based regression separately. Independent S0 verification
accepted 1,544/1,544 evidence objects without search or cache. The
locked executable and Ofuda matched byte for byte.

Six changes in a disposable copy left seven obligations open. They
changed the wrapped initial depth, accepted a premature retained edge,
dropped a byte from the helper allowance, ignored the restored call
link, admitted equality at the threshold and changed the inclusive
capacity guarantee to a strict one. The image regression also removes
each required event from the marks in turn and checks rejection.

Each row below covers 48 alternating-order pairs from four launches
with a 512 KiB process stack limit on a shared arm64 host. Each method
won or lost based on milliseconds per batch after division by the
reported repetitions. All 144 checksums matched, including across
launches. Times exclude file loading and parent graph construction.

| Workload | Baseline median ms | Optimized median ms | Median paired speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| 131,072 counter queries | 10 | 0.219 | 51.14× | 48 |
| 4,096 layouts, groups of 8 | 20 | 2.5 | 8.00× | 48 |
| 4,096 layouts, groups of 32 | 20 | 0.625 | 32.00× | 48 |

The first comparison counts admissible increments one by one versus
the constant-time formula on small limits. The other two recheck the
normalized graph for every layout versus once per group. Both methods
check every caller against the counting reference and exact capacity
boundary. The fast method repeats a batch 32 times for arithmetic and
eight times for graph reuse to reduce whole-millisecond rounding.
These timings measure verification and arithmetic only.

## Reproduction

Use the pinned Kamotsu 0.2 tools on PATH. From the repository root
stage a temporary package tree. The portable proof and test steps
need no XNU image.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-stack-diagnostics
p="$out/reentry"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$out/"
cp -R "$src/reentry/src" "$src/reentry/Kamotsu.toml" "$p/"
cp -R "$src/reentry/bench/src" "$src/reentry/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"; do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/nestbench"
printf '%s\n' '[capabilities]' 'allow = ["io","alloc","env","fs","time"]' > "$out/read.toml"
kamotsu --package "$b" verify --policy "$out/read.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/release.sha256"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
shasum -a 256 -c "$out/release.sha256"
```

For the image regression, use the parent guide's authenticated
`kernel` input. A different image needs separate review.

```sh
for trial in 1 2 3 4; do
    (ulimit -s 512 && "$bin" "$kernel") > "$out/pair-$trial"
done
```
