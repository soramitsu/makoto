# Recovering the phase of a hidden cycle

The [Makoto driver](src/main.mkt) compares [phase](../README.md),
[pairs](../../split/probe/capped/pairs/README.md) and
[ticket](../../../stream/replay/README.md) with an independent
finite oracle. It checks the returned path and every fitted sensor
against the unmodified observations. It also calls `phase::attempt`
separately, so a fit found only by falling back to `pairs::learn`
would fail the positive grid.

## Why the oracle suffices

For cap C, each prefix has C + 1 observations one tick apart. The
first and last are the marker C − 1. Every interior reading excludes
that value. No state can repeat among the first C observations. If
positions i < j < C shared a state, taking another C − j ticks
from i would produce the marker strictly before the first return.
Thus all C states are visited and only the initial state can emit
the marker at tick C. Every feasible trajectory repeats this cycle.
Its minimum size is exactly C.

The oracle enumerates every assignment of a point sensor to the
interior states, including repeated values. Any feasible table of
intervals admits such an assignment by taking a point in each
state's intersection of readings. For each table, `generates` tracks
the set of reachable positions after each observation, starting at
the marker. It enumerates up to C successive ticks from the lower
bound of the gap. Longer intervals repeat the same destinations.
Taking the residue before adding an offset also handles a gap ending
at `usize::MAX`. The oracle calls no solver, path reconstruction or
transition helper.

## Cases

* **Seven states.** After the marker 6 come two [0,1], two [2,3],
  two [4,5] and another 6. Observe 0, 2 and 4 after independent gaps
  starting at either two or three ticks. After one to four fully
  masked samples, observe one member of each pair followed by the
  other. Independently reverse each pair. The first pair begins
  one tick after the final mask. The next two pairs either both
  start immediately or both allow any positive delay. There are
  8 orders × 8 gap patterns × 4 mask counts × 2 schedules = 512
  cases. Each has up to 64 possible tables.
* **Four interchangeable positions.** Start with 4, four [0,3]
  readings and another 4. Observe 0, 1 and 2 after independent
  gaps starting at one or two ticks. After one to four masks,
  observe a permutation of 0, 1, 2 and 3 at consecutive ticks,
  beginning one tick after the last mask. The 24 permutations
  × 8 gap patterns × 4 mask counts give 768 cases. Each has up to
  256 tables.
* **Exclusion.** The [earlier control](../../split/probe/capped/pairs/bench/README.md)
  0,0,3,3 requires both high positions to emit 3, conflicting with
  the earlier 2. `phase::attempt` must remain undecided on the
  16-row case. `phase::learn`, `pairs::learn` and `ticket::learn`
  must all agree with the oracle's exclusion. A 12-row version
  also runs in the portable examples.

Every uncertain gap ends at `usize::MAX`. Masks allow any positive
delay and the full signed 64-bit reading range. The two positive
families deliberately leave a wide gap before the final exact run,
so at least one compatible phase is attainable. The ticket budget
is four million row attempts. Exhaustion fails a comparison.

## Results

| Family | Cases | Pairs settled | Additional fits | Phase settled |
| --- | ---: | ---: | ---: | ---: |
| Seven states | 512 | 497 | 15 | 512 |
| Four interchangeable positions | 768 | 753 | 15 | 768 |

All 1,280 fits passed the oracle, the direct `phase::attempt`
check, the full `phase::learn` check and the ticket comparison.
The 30 additional fits were previously undecided. These counts
apply only to the generated families. A remaining ambiguity in
a different log can still produce status 3.

## Native benchmarks

The `seven` and `quartet` lines show total cases, answers previously
settled by pairs, and additional fits from phase. Each `previous`
line gives a workload ID and the earlier solver's outcome, with 8
for undecided and any other value the fitted size. Timing rows
give workload ID, trial index and three groups of three numbers,
each ordered phase, pairs, ticket. The groups are the counter on
the returned model, the repetition count and elapsed milliseconds.
Counters can represent different work across solvers.

| ID | Case |
| ---: | --- |
| 0 | Constrained late fit from the previous benchmark, suffix 0,1,2,3 |
| 1 | Early fit from the previous benchmark, same suffix |
| 2 | Seven states, gap openings 2,3,3, three masks and suffix 0,1,2,3,4,5 |
| 3 | Four interchangeable positions, openings 1,2,2, four masks and suffix 2,0,1,3 |

The oracle and fixture preparation run outside timed regions. Each
batch includes scratch initialization, solving and independent
verification of the returned fit. Every call must produce the same
answer and counter as the untimed reference. The batches rotate
through all six orderings twice per workload. A nonpositive elapsed
time fails the run. Exit 1 flags the exclusion control, 2 the grid,
and 3 through 6 the corresponding timing workload.

### Measured timings

Three launches with a 512 KiB process stack gave 36 batches per
solver and workload on a shared Apple M2 Ultra. Each cell is the
median elapsed time in microseconds per solve. The previous solver
was inconclusive on IDs 2 and 3. Those two timings measure the
cost of the unsuccessful search.

| ID | Phase µs | Pairs µs | Ticket µs | Repetitions per batch in the same order |
| ---: | ---: | ---: | ---: | --- |
| 0 | 16.80 | 818.36 | 502.93 | 32,768 / 512 / 1,024 |
| 1 | 9.75 | 11.15 | 10.24 | 32,768 / 32,768 / 32,768 |
| 2 | 19.32 | 33,359.38 open | 605.47 | 32,768 / 64 / 128 |
| 3 | 18.46 | 21,906.25 open | 2,863.28 | 32,768 / 64 / 128 |

The host was heavily loaded and individual batches varied. The
late control benefits from looking ahead to the exact suffix before
choosing a phase. Both phase and pairs can use the same construction
on the early control. Small differences there are sensitive to
scheduling. These measurements describe these four fixtures.

## Qualification

The phasebench release replayed all 4,081 `makoto-linear/4`
obligations including dependencies. Of those, 363 came from this
driver. Independent verification against the checkout regenerated
every obligation, replayed the evidence without search or cache
and reproduced the executable byte for byte. The binary and Ofuda
hashes remained unchanged. This is an unreviewed local stage S0
release with the trusted backend and runtime recorded in the Ofuda.

All 131 tests and examples agreed across the interpreter, checked
native, ASan and TSan. Interpreter coverage reached 174/302 driver
lines. Portable cases use shorter masks and include an impossible
case. Native `main` exercises the full oracle grid and timing loops.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. These
commands keep generated artifacts and lock files in a temporary
directory.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/blocks layer/split layer/split/probe layer/split/probe/capped layer/split/probe/capped/pairs layer/phase layer/phase/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/phase/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/test.log" 2>&1 || { cat "$out/test.log"; exit 1; }
cat "$out/test.log"
if grep -q 'result differs' "$out/test.log"; then exit 1; fi
kamotsu --package "$b" build --release --unreviewed --native-proofs
bin="$b/target/release/phasebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/phase/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
shasum -a 256 -c "$out/first.sha"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    cat "$out/time$i"
done
```
