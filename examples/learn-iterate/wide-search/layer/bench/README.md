# Native comparison against exhaustive search

The [driver](src/main.mkt) checks the learner twice, with and without
its shortcuts. It visits every length-five log over readings 0, 1 and
[0,1] and four independent delay windows chosen from [1,1], [2,2] and
[1,2]. For each of the 19,683 logs, it tests caps 1, 2 and 3. The
reference enumerates total successor tables, binary sensor tables and
delay choices, taking individual steps. It shares no orbit search with
the solver. A conclusive answer must match the reference minimum or
exclusion. Every fit must also pass `wander::check`.

The fast pass settled **57,369 of 59,049** cases (97.15%). All 1,680
remaining cases were ambiguous and all were resolved by `layer::finish`
with a budget of 4,096. Every fixed-delay case was decisive in both
modes. The optional budgeted pass is outside the polynomial bound.

## Timings

A unit-spaced prefix 0, 1, …, C−1, 0 fixes the orbit at cap C. Fully
masked readings and a final zero have gaps [1, `usize::MAX`]. The
last tick asks for zero (impossible) or one (early fit). This stresses
repeated exploration after a known prefix. The benchmark compares
`ticket::learn` with shortcuts and a million row attempts against
`layer::learn` with shortcuts. Each timed call checks the result.

Three launches on an M2 Ultra with a 512 KiB stack gave 36 pairs
per case. Order alternates within each launch. Times are medians in
microseconds per call, normalized by the repetitions on each side.
The paired ratio is the median of within-pair ratios.

| Rows | Cap | Result | Ticket µs | Layer µs | Paired ratio | Layer faster |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 19 | 2 | Excluded | 23,718.75 | 9.338 | 2,442× | 36/36 |
| 14 | 3 | Excluded | 7,296.875 | 7.141 | 1,060× | 36/36 |
| 19 | 2 | Early fit | 7.195 | 6.760 | 1.016× | 18/36 |

The two exclusions took 81,924 and 36,096 row attempts in ticket.
Layer considered two and three candidate orbits respectively. The
counters have different units. Host contention was high and the
early fit showed no consistent advantage. These are timings for
these logs only.

## Reproduce

Run from the repository root with the pinned Makoto 0.2 tools.
The first line reports unresolved fast decisions. Each timing row
gives length, cap, expected minimum (zero for exclusion), pair,
both counters, both batch sizes and both elapsed milliseconds.

```sh
set -e
base=examples/learn-iterate/wide-search
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
for part in . packing window unit stream stream/replay free layer layer/bench
do
    mkdir -p "$out/$part"
    cp -R "$base/$part/src" "$base/$part/Kamotsu.toml" "$out/$part/"
done
b="$out/layer/bench"
for pkg in "$out/layer" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/layerbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$base/layer/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for run in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$run"
    cat "$out/timing$run"
done
```

The release replayed 2,901 native obligations including dependencies.
All 88 examples and tests agreed across the interpreter, checked
native, ASan and TSan. The interpreter covered 127/208 executable
driver lines. The locked rebuild matched both digests and independent
verification against the published sources accepted the release.
This is local unreviewed stage S0 under `makoto-linear/4`, with the
trusted backend and runtime recorded in the Ofuda.
