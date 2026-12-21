# Predict consecutive counts in one pass

When the caller wants several adjacent predictions, `forecast::fill`
advances a single Newton difference row. It accepts the coefficients
from [the learner](../README.md), a first count, an output slice and
scratch space. The length of the output slice sets the forecast horizon.

```makoto
let coeff = [3i128, -2, 4];
let mut predictions = [0i128; 3];
let mut work = [0i128; 3];
let ok = forecast::fill(&coeff, 2, &mut predictions, &mut work);
// On success the outputs are [3, 9, 19] at counts 2, 3 and 4.
```

The [contract](src/forecast.spec.mkt) proves every output equals
`basis::value(coeff, 0, first + j)` on success. One step writes from
low to high, so each addition reads two entries from the same count.
After reaching count `t` only differences with `j + t <= last` can
affect an output. The [proof](src/forecast.proof.mkt) shows that
trailing zero coefficients and coefficients above the last requested
count can be omitted. A constant uses no scratch. Otherwise one slot
per coefficient is always sufficient.

An empty output succeeds for any nonempty coefficient table. An empty
model, a count range exceeding `usize`, too little scratch or a checked
`i128` addition failure returns false. Both buffers can contain partial
results on failure. On success the scratch row can contain stale higher
differences. Use `basis::predict` if you need the whole state for later
updates.

## Native results

The [benchmark](bench/src/main.mkt) requests four consecutive values.
Each batch changes its starting count with a seeded generator. Before
timing, it compares every output with the polynomial computed by a
separate multiplicative binomial formula. Both sides pay for setup of
the difference row. The driver includes all four outputs in matching
checksums and alternates which method runs first.

| Baseline | Degree | Starting counts | Calls per side | Median baseline / window | Window wins |
| --- | ---: | --- | ---: | ---: | ---: |
| [Generated literal](../../learn-loop-infer/series/src/seventh.mkt) | 7 | 26–29 | 32,768 | 1.83× | 14/16 |
| Four scalar calls | 7 | 26–29 | 32,768 | 3.54× | 16/16 |
| Four scalar calls | 96 | 26–29 | 65,536 | 3.94× | 16/16 |
| Four scalar calls | 96 | 93–96 | 2,048 | 2.62× | 16/16 |

These macOS ARM64 measurements were made on a busy host. The
optimization is for adjacent predictions. It gives no evidence of a
speedup for a single query. The degree-96 coefficient cannot contribute
to the early window and becomes relevant in every later window.

## Reproduce

From the repository root with Makoto 0.2 tools on the path, run

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in learn-newton learn-newton/window learn-newton/window/bench learn-loop-infer/series; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-newton/window"
b="$lib/bench"
bin="$b/target/release/windowbench"
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first"
"$bin"
```

The library replayed 616/616 goals. All 46 tests and examples agreed
with the interpreter under normal native, ASan and TSan builds. The
unreviewed S0 benchmark replayed 817/817 goals in independent verification.
Its locked executable and Ofuda were byte-identical.
