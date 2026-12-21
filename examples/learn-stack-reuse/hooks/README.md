# Bounded allocator hooks and diagnostics

[hookbench](src/main.mkt) reserves real `Box<Tree>` nodes from a
secondary list. Each turn builds a tree, probes exhaustion while every
box is live, then scores and reclaims it. The [pool](../README.md)
owns the tree operations. All hook calls and diagnostic writes use
native Makoto.

## What the hooks guarantee

A turn owns its gate and borrows a [fixed eight-byte event buffer](src/report.spec.mkt)
and a separate `Notice`. Each box granted to the request contributes one
copy of its request tag. The buffer keeps the first eight grants. The
notice records the exact number omitted and has dedicated fields for the
primary outcome, nested outcome, total granted, shortage and total
released. A full buffer therefore cannot hide a refusal or release.
No hook allocates a diagnostic string, formats text, calls the system
allocator or performs I/O.

| Gate or event | Outcome | Effect |
| --- | --- | --- |
| An outer handler already owns the gate | `BUSY` | Leave the owner, both lists and every buffer byte unchanged |
| No primary handler is installed | `MISSING` | Leave both lists and the buffer unchanged, then try the backup once |
| Installed handler with no reserve | `EMPTY` | Record shortage and preserve the live tree |
| Installed handler, nonempty reserve, open gate | `GRANTED` | Transfer all boxes and record the bounded prefix |
| Traversal completes | Release | Restore a scrubbed reserve, record how many boxes were returned |

The backup owns the gate while calling `request` with a real, nonempty
reserve. That nested request must return `BUSY`. The outer handler
then completes the transfer and clears the gate. The gate is local to
one turn. It guards these known handlers against reentry and provides
no synchronization between threads.

The reference transfer moves one linked box per iteration and writes
the corresponding event while space remains. The optimized transfer
swaps the two list heads and writes at most eight bytes. Both satisfy
the same postconditions for the counts, tags, untouched suffix and
pool sizes. The order of interchangeable free boxes may differ. Neither
variant promises a particular native heap address.

## Reproduce the checks

Use the Makoto repository root with the 0.2 toolchain on PATH and
a macOS ARM64 host.

```sh
set -e
work="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$work/no-elan"
for part in stack-bound stack-bound/cli stack-reuse stack-reuse/hooks; do
    pkg="$work/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/src" "examples/learn-$part/Kamotsu.toml" "$pkg/"
done
p="$work/learn-stack-reuse/hooks"
q="$work/learn-stack-bound/cli"
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$work/coverage.json"
kamotsu --package "$p" test --native --sanitize
kamotsu --package "$p" build --release --native-proofs --unreviewed
kamotsu --package "$q" build --release --native-proofs --unreviewed
bin="$p/target/release/hookbench"
fc="$q/target/release/framecli"
printf '%s\n' '[capabilities]' 'allow = ["io", "alloc", "time"]' > "$work/policy.toml"
kamotsu --package "$p" verify --policy "$work/policy.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$work/original"
cp "$bin.ofuda" "$work/original.ofuda"
kamotsu --package "$p" build --release --locked --native-proofs --unreviewed
cmp "$bin" "$work/original"
cmp "$bin.ofuda" "$work/original.ofuda"
/usr/bin/otool -tv "$bin" > "$work/listing.txt"
"$fc" "$work/listing.txt" _mk_fn16 --closed
"$fc" "$work/listing.txt" _mk_fn18 --closed
if "$fc" "$work/listing.txt" _mk_fn19 --closed; then
    exit 1
else
    test "$?" -eq 1
fi
```

The measured release inlined the hooks inside `turn`. Two direct
`bl _mk_fn16` instructions remain in `batch`. Inspect symbol identities
and regenerate the full listing if source or toolchain settings change.

| Entry | Routines | Instructions | Own frame | Peak SP displacement |
| --- | ---: | ---: | ---: | ---: |
| `turn` · `_mk_fn16` | 1 | 367 | 32 B | 32 B |
| `batch` · `_mk_fn18` | 2 | 621 | 176 B | 208 B |

The [frame checker](../../learn-stack-bound/README.md) bounds stack
pointer displacement in the generated code reachable from these
entries. Its last invocation above is a negative control. `run` at
`_mk_fn19` reaches system allocation, final system frees, clocks and
output, and is rejected. Those operations are outside the bound.
The proof does not cover arbitrary third-party callbacks, signal
handlers, every memory access, or all machine code the compiler could
generate. An earlier vectorized fill produced unsupported instructions
and the checker refused it. The measured variant uses a bounded
sequence of stores with an early exit for each occupancy.

The measured executable’s raw file SHA-256 was
`00235465465d69d528860f7cb65b21803fa3ee0551c127bd2569866b9849a5bc`.
The unreviewed release is a local verification rehearsal. Verification
replayed all 705 obligations without search or cache. Four allocator
tests and 22 executable examples include a busy request on a nonempty
reserve, missing and empty handling, a partially written log, exact
capacity, overflow and reuse with a different request tag. All 26 agreed
across the interpreter, native build, ASan and TSan. The locked rebuild
reproduced the executable and Ofuda byte for byte.

## Paired benchmark

Run three sweeps in the same shell after the commands above.

```sh
for sweep in 1 2 3; do
    (ulimit -s 512 && "$bin") > "$work/pairs-$sweep.txt" || exit 1
done
```

Each repetition includes two complete turns. The first exercises the
missing handler, blocked nested call and a left chain. The second uses the
installed handler and a zigzag chain. Both exhaust the pool, evaluate
the live tree and reclaim it. The batch checks both score bytes,
all notice fields and all eight buffer positions each time. It compares
the first byte directly and encodes the remaining seven as base-257
digits, which fit exactly in a 64-bit word. A mismatch or differing
output checksum makes the program fail.

Each sweep contains 12 pairs per size, alternating policy order and
using the same runtime-generated request tags for each side. The
measurements below used an Apple M2 Ultra running macOS 27.3 with a
512 KiB shell stack limit. Columns show the median wall time per batch
and the median of the 36 individual time ratios. A ratio above one
favors the whole-list transfer.

| Nodes | Repetitions | One box | Whole list | Median ratio | Whole list faster / tied / slower |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 524,288 | 35.5 ms | 43.5 ms | 1.23× | 20 / 2 / 14 |
| 2 | 524,288 | 26 ms | 55.5 ms | 0.98× | 16 / 2 / 18 |
| 3 | 524,288 | 81 ms | 71.5 ms | 1.27× | 24 / 0 / 12 |
| 4 | 524,288 | 116.5 ms | 107.5 ms | 1.03× | 19 / 0 / 17 |
| 5 | 524,288 | 115.5 ms | 91 ms | 1.25× | 26 / 0 / 10 |
| 6 | 524,288 | 187 ms | 187 ms | 0.98× | 18 / 0 / 18 |
| 7 | 524,288 | 182.5 ms | 166.5 ms | 1.11× | 23 / 0 / 13 |
| 8 | 524,288 | 217 ms | 181 ms | 1.28× | 24 / 0 / 12 |
| 31 | 65,536 | 94.5 ms | 56.5 ms | 1.69× | 23 / 0 / 13 |
| 131,072 | 16 | 107 ms | 61 ms | 1.31× | 22 / 1 / 13 |

All 360 paired checksums matched. The host was busy. At 131,072 nodes
the whole-list batches ranged from 12 to 241 ms. The small cases showed
mixed results, including slight paired slowdowns at two and six nodes.
Computing a median within each column separately can even reverse the
direction of the median paired ratio, as at one node. The whole-list
optimization bounds transfer and logging work independently of size.
Building and consuming the actual tree still takes linear time.
