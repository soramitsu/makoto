# Checking the complete learner against small machines

The [native driver](src/main.mkt) compares `refute::learn` with an
independent finite-state oracle. It also measures the cost of finding
a minimum machine or proving a cap impossible. The two modes have
identical input logs and storage limits. The direct mode begins at
one state. The optimized mode begins at the maximum number of
pairwise disjoint reading bands.

## Independent oracle

For each of four positions choose a reading from `[0,0]`, `[1,1]` or
`[0,1]`. The initial delay is zero. For each of the three remaining
positions choose a gap from `[1,1]`, `[2,2]` or `[1,2]`. These choices
give `3⁷ = 2,187` different logs.

For each log the oracle tries machine sizes one, two and three in
ascending order. At size `n`, it considers up to `nⁿ` total successor
tables, `2ⁿ` binary output maps and eight delay assignments. It checks
the selected delays against their individual windows, then follows
each table one tick at a time. The first fit gives the minimum.
Enumerating tables with initial state zero is sufficient because the
states can be renamed. Used states must emit zero or one under these
integer-valued bands. Unused states can take either value.

Each launch compares both learner modes at caps one through three
against this result. That gives 13,122 calls. At each cap the driver
requires a proved rejection if no machine fits within the cap.
Otherwise it requires the oracle's minimum state count and independently
calls `wander::check` on the returned path and sensor. Two valid
machines may choose different entries and delays.

The driver also calls `refute::replay` for each of the 13,122 answers.
Its lower limit follows from the oracle. If one state fits, every band
shares a bit. Otherwise both singletons must occur, and the maximum
number of pairwise disjoint bands is two. The direct mode always uses
one as its lower limit. The upper limit is the requested cap on rejection
or one less than the minimum on success. Four unit-gap controls check
the oracle itself against `0000` (one state), `0101` (two), `0100`
(three) and `0001` (more than three).

## Failure and boundary cases

* A one-cell buffer must report insufficient storage. This result
  cannot stand in for evidence that no fit exists.
* A rejection with ample storage must pass `refute::replay`. Removing
  the last cell or corrupting the root must invalidate it.
* An independent delay window from one to `usize::MAX` admits a fit.
  Replacing its final visit by a zero-delay visit must invalidate the
  witness. A zero lower bound on a noninitial input gap must be
  diagnosed as malformed.

Exit status one signals a failed control, two a table-oracle mismatch,
and three through five a failed timing workload. Setup, controls and
enumeration run before timing. The checks run in each release launch,
independently of the interpreter's example diagnostics.

## Workloads

Every reading band is centered at a multiple of four with radius one.
All noninitial gaps are one tick except the final gap of workload 1.
The sensor capacity limits the machine size. There are 2,048 search
cells per timed run and 1,024 for the small oracle.

| ID | Log | Cap | Required answer |
| ---: | --- | ---: | --- |
| 0 | 16 disjoint bands, alternating low and high | 15 | No fit. Every band needs a different state. |
| 1 | 12 disjoint bands in descending order, then the last band again after `[usize::MAX−1, usize::MAX]` ticks | 12 | 12 states. A self-loop at the end is one witness. |
| 2 | Eleven copies of one band, then a disjoint band | 12 | 12 states. Any earlier repeated state forces the final reading to repeat an earlier one. |

The third log has only two disjoint bands. It tests how much the
optimization helps when timing determines the minimum.
The first two logs stress the cost of trying sizes that the
disjoint-band bound can eliminate outright.

The `tried` field counts cells in the proof rejecting smaller sizes.
Search at the winning size is excluded from this count and included
in elapsed time. A zero count can occur on success or rejection.

For the first two workloads every rejected size `k` has `k` entries
and fails on its first repeated state after `k+1` visits. The direct
proof therefore needs the sum of `k(k+1)` through the last rejected
size. In workload 2 each rejected orbit conflicts only at the twelfth
reading, taking twelve cells. Packing skips the sole one-state orbit
there. The driver checks these expected counts on every timed call.

Initial allocation of the cell array and preparation of the log occur
outside the timer. Each timed call includes the fit and its certificate
checks. For a positive result the driver calls `wander::check` again.
Cell storage is reused across calls. Each path gets its own batch
size so the fast measurements clear the millisecond timer resolution.
Nonpositive durations fail the launch.

## Native release measurements

The table shows medians of elapsed microseconds per fit. Each workload
ran for 12 alternating pairs on each of three launches. The speedup
column gives the median of the 36 individual paired ratios after
adjustment for batch size. The shared host was an Apple M2 Ultra
running macOS 27.3.

| ID | Rejected cells, direct → optimized | Batch sizes, direct / optimized | Direct µs | Optimized µs | Paired speedup | Optimized wins |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,360 → 0 | 512 / 16,384 | 127.930 | 0.519 | 69.93× | 36/36 |
| 1 | 572 → 0 | 1,024 / 4,096 | 11.230 | 1.587 | 6.51× | 31/36 |
| 2 | 792 → 780 | 1,024 / 1,024 | 73.242 | 55.664 | 1.28× | 22/36 |

All 108 timed pairs passed. All three launches completed with a 512 KiB
stack, including the oracle checks. Wall times fluctuated substantially
on the shared host. On the two-band log there was one tie and the three
per-launch median speedups were 1.41×, 2.60× and 0.96×. There is little
evidence for a consistent timing advantage on that log. The verified
cell counts give a reproducible comparison of the work eliminated
before searching the successful size.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. Copy only
the source packages into a temporary directory to keep evidence and
build outputs separate.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search
for d in . window packing complete complete/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/Kamotsu.toml" "$src/$d/src" "$out/$d/"
done
b="$out/complete/bench"
kamotsu --package "$out/complete" fmt --check
kamotsu --package "$out/complete" proof-coverage --report "$out/joint.json"
kamotsu --package "$out/complete" test --native --sanitize --coverage-report "$out/joint.info"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/jointbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/complete/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

The eleven output fields are workload ID, log length, cap, expected
minimum (zero for a rejection), pair index, direct and optimized
`tried` counts, direct and optimized batch sizes, then direct and
optimized elapsed milliseconds. Direct runs first on even indices.

The checked build, ASan and TSan each agreed with the interpreter on
all 39 tests and examples. No observed example result differed.
Interpreter coverage was 155/251 executable driver lines. The release
executable runs the exhaustive and timed workloads. Both release builds
replayed all 1,606 proof obligations including dependencies. The locked
rebuild matched the previous binary and Ofuda byte for byte. Verification against the published
sources replayed all 1,606 evidence objects without cache or search.
The specifications were unreviewed and the stage S0 native backend is
part of the trusted base.
