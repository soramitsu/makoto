# Native benchmark for splitting reading bands

[The driver](src/main.mkt) uses a signed marker, a low reading,
a disjoint high reading and an uncertain band spanning both. A
prefix of three unit gaps returns from the marker to the marker
with two uncertain observations between. At cap three, the prefix
and the three disjoint readings force a cycle with one state for
each reading. The next observation is low. It is followed by fully
masked observations and a final pair one tick apart.

* Two high readings in that final pair are impossible. The unique
  high state would have to be its own successor.
* A low reading then a high reading has minimum size three. Assign
  state one to low and state two to high. Every uncertain gap has
  at least three admissible delays, so every position on the cycle
  can be reached without summing timestamps.

## Decision checks

There are 1,024 generated inputs. The driver crosses lengths 9
through 24, the two suffixes and two types of observation. The
point labels are 0 and 1. The interval labels are [−4, 0] and
[1, 6]. All inputs use `i64::MAX` for the marker. The first
uncertain delay starts at 1 through 8 or at `usize::MAX` minus 32
through 39. All uncertain gaps end at `usize::MAX`.

The driver checks every [band](../README.md) decision against the
two arguments above. [Probe](../../split/probe/README.md) must
agree whenever it gives a definite answer. Every fit must also
pass `wander::check` on the original log.

The band solver settled all 1,024 cases. Probe settled 436 and
returned status 3 in the remaining 588. Relative to probe, band
splitting established 140 additional minimum fits and 448 new
exclusions. These cases have a tight cap by construction. A loose
cap can prevent splitting entirely.

## Timings

The native timing loop compares `ticket::learn` with its shortcuts
and one million attempts against `bands::learn`. Each call checks the
expected decision. All three 14-row logs use point labels. The first
uncertain gap starts at 1 except for the late fit, which starts at
2. Both algorithms can decide these logs. The [probe](../../split/probe/README.md)
status is checked separately. Its two linear search budgets are
insufficient for the exclusion and late fit.

Three native launches on an Apple M2 Ultra used a 512 KiB stack.
Each launch alternated call order over 12 pairs per workload.
Times are median microseconds per solve, including fit validation.
The paired ratio is the median of the 36 within-pair ratios of
ticket time to band time, after dividing by batch sizes. Ratios
below one favor ticket.

| ID | Decision | Ticket attempts | Ticket µs | Bands µs | Paired ratio | Bands faster |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | Exclusion | 24,069 | 8,125 | 46.94 | 192× | 36/36 |
| 1 | Late fit | 14,231 | 2,968.75 | 59.39 | 51.0× | 36/36 |
| 2 | Early fit | 15 | 6.81 | 52.12 | 0.132× | 1/36 |

The host was heavily shared. Timing magnitudes varied considerably.
For an early fit, probe can exploit the short path directly.
When long gaps defeat probe and the disjoint observations fill
the cap, band splitting can avoid large numbers of row attempts.

## Qualification

The library replayed 3,041 native obligations. Its 90 tests and
examples agreed in the interpreter, checked native, ASan and TSan,
with 89/95 executable lines covered by the interpreter. Five separate
mutations left open goals. They let a loose cap qualify, treated an
undecided sweep as exclusion, rejected touching endpoints, ignored
a changed upper bound and removed the path check on the original
observations.

The driver replayed 3,426 obligations with dependencies and all 109
tests and examples agreed across the same four modes. Interpreter
coverage reached 41/126 driver lines. The release executable checks
the full family and runs the timing loops. Independent verification
against the checkout regenerated the goals and replayed every
certificate without cache or search. A locked rebuild reproduced the executable and
Ofuda byte for byte.
This was a local unreviewed `makoto-linear/4` build under stage S0,
with the trusted native backend and runtime recorded in the Ofuda.

## Reproduce

Run from the repository root with the Makoto 0.2 tools on `PATH`.
The first line gives case count, additional fits and additional
exclusions over probe. Subsequent rows give workload, pair index,
ticket attempts, two repetition counts and elapsed milliseconds for
ticket and bands respectively.

```sh
set -e
src=examples/learn-iterate/wide-search
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
for part in . window unit free packing layer stream stream/replay layer/split layer/split/probe layer/bands layer/bands/bench
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/Kamotsu.toml" "$src/$part/src" "$out/$part/"
done
p="$out/layer/bands"
b="$p/bench"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
kamotsu --package "$p" proof-coverage --report "$out/library.json"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/bandbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/bands/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for n in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$n"
    cat "$out/timing$n"
done
```
