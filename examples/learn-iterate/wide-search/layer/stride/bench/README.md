# Non-adjacent exclusions and transient fits

The [native driver](src/main.mkt) compares [stride](../README.md),
[phase](../../phase/README.md), [pairs](../../split/probe/capped/pairs/README.md)
and [ticket](../../../stream/replay/README.md) against an independent
oracle. It tests both `stride::learn` and `stride::attempt`, and
checks the exclusion-only pass separately on every binary log.
A fit must pass `wander::check` against the original time windows
and readings. An invalid status or lost prior decision fails the run.

## Independent oracle

`minimum` enumerates ordinary deterministic successor functions with
one, two and three states. There are 1, 4 and 27 tables respectively.
At each size the oracle tries every binary assignment to the states,
including repeated outputs. Naming the initial state zero loses no
generality. The binary fixtures use readings {0}, {1} and [0,1].
If an interval-valued sensor fits, each state's readings have a
nonempty intersection containing at least one of those two points.

`generates` walks each successor function explicitly. For each
observation it keeps all states reachable under the window, starting
with the singleton initial state at tick zero. At most two steps
lead into a cycle. Every possible cycle length divides six. For a
lower delay bound of at least two the oracle can therefore subtract
complete groups of six ticks while retaining at least two ticks.
For each possible origin, n consecutive ticks cover all destinations
reachable from the first of those ticks onward in an n-state machine.
This bounds the work even on an exact maximum delay. The oracle
never calls the solver's transition, period or reconstruction helpers.

## Fixtures

- **Mixed logs** cover the 81 combinations of four readings and the
  125 assignments of three time windows. Each gap can be one tick,
  two ticks, exactly M, [M − 1,M] or [1,M], with M = `usize::MAX`.
- **Forced exclusions** start with a fully masked reading at tick
  zero and three more masked readings. Then come two pairs of
  opposite readings, one pair a tick apart, the other two ticks
  apart. One to five additional masks precede the last pair. An
  internal masked sample splits its delay into two exact gaps.
  All free arrivals use [1,M] or [M − 7,M]. Each pair can run in
  either direction. The four final splits are (1,2), (2,1), (M − 1,1)
  and (M − 2,M − 1). On the tested 64-bit system M is divisible
  by three. Each total is divisible by three, including the last
  total, which cannot be represented in one word. The first two
  pairs exclude periods one and two. The last pair then excludes
  period three. Every pair starts after any possible transient.
- **One-tick controls** repeat each forced case with the last
  delay perturbed by one. Its total is no longer divisible by
  three. A three-cycle emitting 0,0,1 supports both orientations
  at either nonzero residue. Every free arrival spans all three
  phases. The first two pairs still exclude smaller periods.

The program requires ticket to agree with the oracle within four
million row attempts. The targeted exclusions must all be identified
directly by `stride::excludes` and `stride::attempt`, even with stale
scratch marks on entry to `excludes`. At least one case must improve
over both prior solvers.

Each `grid` line gives the family (0 mixed, 1 forced, 2 one-tick),
the number decided by either prior solver, additional exclusions,
additional fits and cases still open. All decisions must agree with
the oracle. A driver error reports the family and fixture code.
For example, `classify(49, 1)` is the overflow exclusion in timing
workload 3, and `classify(49, 2)` is its feasible neighbor.

The native grid compared 10,765 logs. Every result agreed with
both the successor-table oracle and ticket. The previous solvers
left every forced exclusion open. Stride settled all 320 before
the two-window fallback. These counts apply to the generated logs.

| Family | Prior decisions retained | Additional exclusions | Additional fits | Still open |
| --- | ---: | ---: | ---: | ---: |
| Mixed | 10,125 | 0 | 0 | 0 |
| Forced | 0 | 320 | 0 | 0 |
| One-tick | 320 | 0 | 0 | 0 |

## Native benchmarks

Both 16-row fits retain the workloads from the [previous benchmark](../../phase/bench/README.md).
They use the same short scratch arrays and both have five disjoint
labels. The 28-row control starts with values 0 through 23 on
consecutive ticks, then returns to 12 and emits 13,14,15. It requires
24 states and a nonzero cycle entry. The positive timing controls
check a lower bound from the distinct readings, exact attainment by
an original-log witness, and agreement with ticket.

| ID | Workload |
| ---: | --- |
| 0 | Constrained late fit |
| 1 | Early fit |
| 2 | Twelve-row exclusion with split (1,2) |
| 3 | Twelve-row exclusion with split (M − 2,M − 1) |
| 4 | Twenty-four states with twelve transient positions |

Every launch rotates through all six batch orders twice. Each timed
solve includes local scratch initialization and checks the returned
status, number of states and stage counter. Positive solves include
witness validation. Setup and oracle enumeration are outside the
timed region. The `previous` lines record workload and prior answer.
Zero means exclusion, 25 means inconclusive and the other values
are minimum state counts. A timing row gives workload, trial, three
stage counters, three repetition counts and three elapsed times in
milliseconds. Within each triple the order is stride, phase, ticket.
Counters are stage-specific. Divide each duration by its own
repetition count to compare time per call. Exit code 1 indicates a
grid failure. Codes 2 through 6 identify the corresponding timing
workload in order, including an unexpected answer or a nonpositive
elapsed time.

### Measured timings

Three launches of the same release on a shared Apple M2 Ultra used
a 512 KiB process stack. Each cell gives the median microseconds per
solve across 36 batches. Sort the per-call times per solver and
workload, then average positions 18 and 19. The phase timings on IDs
2 and 3 measure the cost of an inconclusive search.

| ID | Stride µs | Phase µs | Ticket µs | Repetitions per batch in that order |
| ---: | ---: | ---: | ---: | --- |
| 0 | 11.37 | 11.38 | 352.05 | 32,768 / 32,768 / 1,024 |
| 1 | 6.67 | 7.60 | 6.84 | 32,768 / 32,768 / 32,768 |
| 2 | 8.68 | 5,890.63 open | 197.27 | 131,072 / 64 / 256 |
| 3 | 8.45 | 6,015.63 open | 285.16 | 131,072 / 64 / 256 |
| 4 | 43.15 | 224.49 | 19.78 | 8,192 / 4,096 / 4,096 |

On the two exclusions, ticket needed 4,216 and 4,211 row attempts.
Stride resolved those logs in about 1/23 and 1/34 of ticket's
median time respectively. On the transient, stride used about a
fifth of phase's time. Ticket was fastest on that exact-tick log.

Both early and late fits use the existing phase path. The host was
heavily loaded. On workload 2, for instance, ticket batches of 256
solves took 7 to 315 milliseconds. Small timing differences and
precise speed ratios will vary with scheduling.

## Qualification

The `stridebench` release replayed 4,335 `makoto-linear/4` obligations
across 52 source files, including 297 obligations in this driver.
Independent verification against the checkout regenerated every goal,
replayed the evidence without a cache or search and rebuilt the same
executable byte for byte. Both executable and Ofuda hashes remained
unchanged. This is a local unreviewed S0 release with the trusted
backend and runtime recorded in its Ofuda.

All 142 tests and examples agreed across interpreter, checked native,
ASan and TSan runs. Interpreter coverage reached 187/352 executable
driver lines. The five driver examples include mixed logs, a transient
fit, and ordinary and overflow exclusions with one-tick controls.
Native `main` runs the full grid and timed batches. The grid is
differential testing. The solver's exclusion and minimality guarantees
come from its contracts and proofs.

## Reproduce

Use the pinned Makoto 0.2 tools on `PATH` at the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/blocks layer/split layer/split/probe layer/split/probe/capped layer/split/probe/capped/pairs layer/phase layer/stride layer/stride/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/stride/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$b" build --release --unreviewed --native-proofs
bin="$b/target/release/stridebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/stride/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
shasum -a 256 -c "$out/sha"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    cat "$out/time$i"
done
```
