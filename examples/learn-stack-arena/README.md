# Bounded allocation and iterative tree scoring

Use this example to score compact tree records in a shared, preallocated
arena. The checked entry point covers the capacity test, reservation,
tree construction, traversal, cleanup and rollback. The generated
scoring path makes no calls to the system allocator.

## Calling the visitor

Each `arena::Record` contains supply and demand bytes and two `u32`
child indices. Indices are relative to the input slice. An index
outside that slice is an empty edge. A shared child contributes once
per path. Even cycles have a finite meaning because each edge consumes
one level of the depth budget. Zero depth includes no nodes.

```makoto
use arena::Record;
use walk::Node;

let x = [
    Record { supply: 8, demand: 13, left: 1, right: 1 },
    Record { supply: 125, demand: 4, left: 2, right: 2 },
];
let mut pool = [Node { supply: 7, demand: 9, left: 1, right: 1 }; 3];
let mut top = 1usize;
let mut ids = [0usize; 2];
let mut depths = [0usize; 2];
let out = arena::run(&x, 0, 2, true, &mut pool, &mut top, &mut ids, &mut depths);
```

The result is `[1, 255, 21]`. The leading byte signals success.
The two totals saturate independently. Slot zero remains live, slots
one and two are erased and available for reuse, and `top` returns to one.

Pass an arena cursor at or below the pool length. The two frame buffers
must be zero-filled and equally long. If either the available node slots
or frame capacity is insufficient, `run` returns `[0, 0, 0]` with the arena
unchanged. A successful empty prediction returns `[1, 0, 0]`.

## What is proved

The [contracts](src/arena.spec.mkt) and [lemmas](src/arena.proof.mkt)
cover arbitrary inputs satisfying the stated workspace conditions.

1. `reserve` compares the requested slot count with the remaining
   capacity before adding. An exact fit succeeds. A failed reservation
   leaves the cursor unchanged, including at `usize::MAX`.
2. The [implementation](src/arena.mkt) gives `evaluate` an exclusive
   slice of exactly the reserved slots. Each write extends a checked
   prefix of decoded nodes. The `bridge` lemma proves by induction on
   depth that the recursive two-channel score on compact records equals
   [the original indexed specification](../learn-inductive-visitors/src/walk.spec.mkt)
   on the constructed tree.
3. With `fast = false`, `run` uses the complete depth-first traversal.
   With `fast = true`, two consecutive forks select ordinary pruned DFS.
   Other inputs use the streaming traversal, which keeps unary paths
   in locals. Both [optimized schedules](../learn-stack-visitors/README.md)
   return the same two bytes as the reference and restore all frames
   to zero. The choice affects speed only.
4. `evaluate` proves that every slot in its loan is erased before the
   loan ends, even if both scores saturate immediately. Erasure means
   zero features and two `usize::MAX` links. `release` rewinds the
   cursor. The outer `run` contract proves that the cursor and both
   frame buffers are restored, earlier allocations survive, and slots
   beyond the reservation are unchanged. The low-level `release`
   operation alone moves the cursor. Use `run` for the full lifecycle.

The allocator reclaims slots for later calls in the same region.
Backing storage belongs to the caller. Supplying it requires one
`walk::Node` slot per input record and two `usize` slots per depth level.
Construction and erasure take linear time in the record count.
A DAG with many paths can still take exponential traversal time.
The score specification and recursive proofs are erased at runtime.

## Native stack boundary

The measured macOS ARM64 binary uses `_mk_fn17` for the transaction
and calls only `_mk_fn40`, a leaf. The `--closed` check accepted both
routines and all 521 instructions. The maximum combined stack-pointer
displacement is 160 bytes from entry, made up of 112 and 48 bytes.
See [the frame checker](../learn-stack-bound/README.md) for the
instruction checks and assumptions. The release executable had SHA-256
`e38a0c707f74e6a9488c7ac1787b39d8250c587ad968d10cc94c3bf87b928e18`.
Check the symbols again for any different binary.

This bound includes the arena allocator and visitor. It excludes
provisioning the caller's buffers, the benchmark clock, printing and
process startup. The benchmark allocates its backing vectors outside
the timed and checked routine. Makoto stage S0 lowering remains trusted.

## Reproduce from the repository root

Put Makoto 0.2 tools on the path. These commands use a temporary copy
for the local policy, lock files and generated evidence.

```sh
set -e
out="$(mktemp -d)"
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
for dep in learn-inductive-visitors learn-stack-visitors
do
    mkdir -p "$out/$dep"
    cp -R "examples/$dep/Kamotsu.toml" "examples/$dep/src" "$out/$dep/"
done
pkg=examples/learn-stack-arena
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize

printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
bin="$b/target/release/stackarenabench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
wc -l "$out"/timings.*
```

The library replayed **1,034 of 1,034** obligations under
`makoto-linear/4`. All 56 tests and examples, including 14 in the arena
module, passed in the interpreter and agreed under normal native,
AddressSanitizer and ThreadSanitizer builds. Independent verification
replayed **1,208 of 1,208** release goals without search or a cache.
The locked rebuild matched both executable and Ofuda. This is a local
unreviewed release.

Four separate changes in scratch copies produced `K0201` errors under
`kamotsu check`. Rejecting an exact fit broke `reserve`. Retaining the
current cursor broke `release`. Omitting the write in `wipe` broke its
vacancy assertion. Swapping the child indices broke the decoder's
field correspondence.

## Native measurements

The [driver](bench/src/main.mkt) runs 16 alternating pairs per case.
It checks expected scores, nonzero and out-of-range roots, guard slots,
erased nodes and both frame arrays. Timings include allocation from the
pool, decoding, scoring, erasure and release. All 384 pairs completed
across three runs with a 512 KiB shell stack limit.

| Input | Calls per batch | Median full ms | Median adaptive ms | Median paired ratio |
| --- | ---: | ---: | ---: | ---: |
| 131,073-node alternating path | 24 | 18 | 10 | 1.50× |
| Fork every 1,024 levels | 24 | 18 | 13 | 1.25× |
| Fork at every level | 16 | 16 | 16.5 | 1.00× |
| Both channels saturated at root | 24 | 15 | 6 | 2.50× |
| Complete 63-node tree | 65,536 | 21 | 22 | 1.00× |
| Same tree with only supply saturated | 65,536 | 23.5 | 24 | 1.00× |
| One-million-step unary cycle | 4 | 12 | 7 | 1.67× |
| 131,073-node path cut to three levels | 32 | 8 | 8 | 1.00× |

The last column is the median of 48 individual `full_ms / adaptive_ms`
ratios per case. Each timing column is a separate median. Ratios above
one favor the adaptive visitor. The largest gains came from saturation
and unary paths. Dense trees and shallow cutoffs showed little median
change on this shared host.
