# Allocate real tree nodes through two reserve handlers

[callbackbench](src/main.mkt) uses the [stackreuse](../README.md) box
pool. The primary list starts empty. A reserve holds individually
allocated `Box<Tree>` values. A request with no primary slots invokes
`refill`, which dispatches to one of two Makoto handlers using the
caller’s `Refill` value.

* `One` detaches a single box and moves it to the primary list.
* `All` swaps the empty list with the entire reserve in constant time.

For a tree of size *n* greater than zero, `turn` proves exactly *n*
successful refills for `One` and one for `All`. Both grant *n* boxes.
An additional request while all nodes are live calls `exhausted`.
The subsequent failed `pool::join` leaves both children untouched.
`pool::consume` scores the tree and scrubs every box while relinking
the reserve. The `returned` callback then records the release count.
The postconditions require one refusal, *n* boxes returned, an empty
primary list and two empty child slots, ready for another turn.

The callbacks are a fixed enum dispatch. No external function pointer
is accepted. Platform allocation during `provision`, final system frees
during `shutdown`, clocks and I/O are outside the measured entry.
Provision can fail partway and the caller iteratively shuts down the
partial reserve.

## Native check

Build from the Makoto repository root on macOS ARM64 with the
Makoto 0.2 toolchain on PATH.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in stack-bound stack-bound/cli stack-reuse stack-reuse/callbacks; do
    pkg="$out/learn-$part"
    mkdir -p "$pkg"
    cp -R "examples/learn-$part/src" "examples/learn-$part/Kamotsu.toml" "$pkg/"
done
p="$out/learn-stack-reuse/callbacks"
q="$out/learn-stack-bound/cli"
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/callbackbench-coverage.json"
kamotsu --package "$p" test --native --sanitize
kamotsu --package "$p" build --release --native-proofs --unreviewed
kamotsu --package "$q" build --release --native-proofs --unreviewed
bin="$p/target/release/callbackbench"
fc="$q/target/release/framecli"
printf '%s\n' '[capabilities]' 'allow = ["io", "alloc", "time"]' > "$out/callbackbench-policy.toml"
kamotsu --package "$p" verify --policy "$out/callbackbench-policy.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/callbackbench.sha256"
kamotsu --package "$p" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/callbackbench.sha256"
/usr/bin/otool -tv "$bin" > "$out/callbackbench.txt"
"$fc" "$out/callbackbench.txt" _mk_fn13 --closed
"$fc" "$out/callbackbench.txt" _mk_fn14 --closed
if "$fc" "$out/callbackbench.txt" _mk_fn15 --closed; then
    exit 1
else
    test "$?" -eq 1
fi
for run in 1 2 3 4 5; do
    (ulimit -s 512 && "$bin") > "$out/callbackbench-$run.txt" || exit 1
done
```

For the measured binary, raw file SHA-256
`7eb13eec587aa650f22f5b5a2b52c7285c806ff371dab8500cc2bdf1cff31264`,
the native compiler inlined the reserve handlers and notification
callbacks inside `turn`. The two calls in `batch` remain direct
`bl _mk_fn13` instructions. Check symbol identities and regenerate the
listing whenever rebuilding with changed source or compiler settings.

| Closed entry | Routines | Instructions | Own frame | Peak SP displacement |
| --- | ---: | ---: | ---: | ---: |
| `turn` · `_mk_fn13` | 1 | 288 | 16 B | 16 B |
| `batch` · `_mk_fn14` | 2 | 415 | 160 B | 176 B |

The [frame checker](../../learn-stack-bound/README.md) follows both calls
and the reachable conditional paths in the complete unedited listing.
The last check deliberately selects `run` at `_mk_fn15`, which reaches
the platform heap, clock and I/O. A successful check there would be
unexpected. This is a bound on SP displacement within the named entries.
It does not certify the entire process, arbitrary external callbacks,
or every address used by stack-relative loads and stores. The compiler,
runtime and disassembler remain trusted. Keep counter order in mind when
changing `Audit`. An earlier layout paired the two refill counters into
SIMD instructions and the checker rejected that listing.

## Benchmark

Each repetition uses a left chain and a zigzag chain with different
leaf values. The executable checks both score bytes against the chosen
leaf, all four counters against the expected resource use and the two
checksums against each other. The source proof covers the exact counts,
pool shapes, allocation failure and cleanup. The benchmark checks the
expected leaf scores at runtime. Each pair shares its seed, alternating
which policy runs first. The timed interval includes slow-path handling,
construction, an exhausted request, scoring and reclamation.

Five launches on an Apple M2 Ultra running macOS 27.3 with a 512 KiB
shell stack limit gave 60 pairs per shape. The table shows wall-clock
medians for each policy and the median of the 60 individual time ratios.
Each double turn visits two trees.

| Nodes per tree | Double turns per batch | One | All | Median One / All | All faster / tied / slower |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 31 | 131,072 | 274.5 ms | 168.5 ms | 1.45× | 42 / 1 / 17 |
| 131,072 | 32 | 329.5 ms | 225.5 ms | 1.52× | 41 / 0 / 19 |

This was a busy shared host. For example, the 31-node bulk batches
ranged from 18 to 397 ms. The workload demonstrates a measured benefit
on this run with substantial scheduling noise. The exact reduction in
refill count follows from the loop invariant independently of timing.
Every compared checksum matched.

The local unreviewed build replayed all 548 goals without a cache.
Verification replayed the same goals without search. A locked rebuild
reproduced both binary and Ofuda byte for byte. All 15 checks agreed
between interpreter, native, ASan and TSan. These include the three
allocator tests for an empty reserve, a single box and reuse of 17 boxes
after exhaustion, plus 12 executable examples from the pool dependency.
