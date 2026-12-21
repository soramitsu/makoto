# Predicting scalar feedback from observed slopes

[`slope::infer`](src/slope.spec.mkt) learns from exact pairs
`current state → next state`. It needs two or more distinct i32 input
states in strictly increasing order. Each output is an i32. Rows can
come from different episodes. No candidate equations, degree limits,
initial-state lists or smoothness parameters are supplied.

The method is nonparametric. It keeps the observations and computes
the smallest Lipschitz constant compatible with them. At an unseen
state, it reports the full interval of responses consistent with that
constant. **This is a conditional prediction.** A new transition may
be steeper than anything observed. There is no guarantee that an
unknown generating function obeys the inferred bound.

## Worked example

| Current state | −4 | −2 | 1 | 5 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Next state | 3 | 0 | 1 | −1 | 2 |

```makoto
use slope::Sample;

fn forecast() -> bool {
    let r = [
        Sample { x: -4, y: 3 },
        Sample { x: -2, y: 0 },
        Sample { x: 1, y: 1 },
        Sample { x: 5, y: -1 },
        Sample { x: 9, y: 2 },
    ];
    let s = match slope::infer(&r) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    let w = slope::predict(&r, s, 3, true);
    s.rise == 3 && s.run == 2 && w.den == 4
        && w.lo == -8 && w.hi == 8 && w.center == 0 && w.radius == 8
}
```

The largest adjacent absolute slope is 3/2, attained at the pair
ending at index 1. At input 3, the observation at 1 permits [−2, 4].
The observation at 5 permits [−4, 2]. Their intersection is [−2, 2].
The midpoint 0 has worst-case absolute error 2. Either endpoint is
possible under the inferred slope bound.

At input −3 the two adjacent constraints meet at 3/2, even though
the observations are integers. At 11 the interval is [−1, 5].
Predictions widen outside the sampled domain when the rate is positive.
If all observed outputs are equal, the inferred rate is zero and the
conditional interval collapses everywhere. An unseen change would
violate that assumption.

## API and arithmetic

- `infer(&rows)` returns `Some(Rate { rise, run, at })` for valid input.
  The fraction is the difference ratio of rows `at-1` and `at`, kept
  unreduced. Short, duplicate and descending inputs return `None`.
- `predict(&rows, rate, x, fast)` requires a rate certified for those
  same observations. Keep the rows unchanged between fitting and use.
  Set `fast` to true for binary search or false for the linear scan.
- `Window` holds signed numerators `lo`, `hi`, `center` and `radius`,
  all divided by `den = 2 × run`. The indices `lo_at` and `hi_at`
  identify observations that attain the respective endpoints.
  Predictions are rational. Feeding one back as an i32 requires a
  separate decision about rounding and range.

At a query x, a row (a,b) supplies the interval from
`b − L |x − a|` to `b + L |x − a|`. The output is the intersection of
these intervals over all rows. Every rise and run is at most 2³²−1.
Signed i128 intermediates handle products, differences and the common
denominator scaling. The examples exercise both signed extrema and a
radius larger than u64.

## What the proofs cover

The [proof module](src/slope.proof.mkt) uses mathematical integers.
The [implementation](src/slope.mkt) checks the finite-width operations
and loop invariants against the [contracts](src/slope.spec.mkt).

- `pair` propagates the adjacent constraints to any pair of samples.
  `minimal` uses the attaining pair to rule out every smaller rational
  rate. The fit takes O(n) time and constant extra space.
- `dominance` and `neighbors` show why only the immediate neighbors,
  or a single endpoint outside the observed range, determine the full
  intersection. Binary search takes O(log n) time per query.
- `sharp` proves that a rational candidate lies in the returned interval
  exactly when it satisfies every sample constraint. The free positive
  scale k permits a common denominator of `k × den`.
- `interpolates` proves the radius vanishes at each observed state.
  `regular` proves the lower, upper and midpoint functions each obey
  the inferred slope bound across any two queries. In particular, both
  extreme functions agree with the samples everywhere they were observed.
- `minimax` bounds the midpoint's absolute error by the radius for every
  feasible rational answer. For any other rational prediction one of
  the two feasible endpoints has strictly greater error.

These results concern single-step predictions on the supplied states.
They do not identify a unique teacher outside the observations, model
noise, infer missing states or provide a statistical confidence level.

## Native benchmark

The [driver](bench/src/main.mkt) generates observations
`x = 2i, y = 37i mod 101` and infers a rate of 64/2 once. Before
timing, it compares every field of both outputs at each input state,
each gap and two queries beyond each end. Each timed query rotates
through those same states and hashes every returned field. Preparation,
fitting and full-field checks are outside the clock. Any disagreement
or checksum mismatch stops the program with an error.

The table reports median milliseconds per batch on macOS arm64 for
six runs of 12 pairs, alternating the schedule that runs first.
Each native release run used a 512 KiB stack limit. All 216 paired
checksums agreed.

| Rows | Queries per batch | Linear ms | Binary ms | Worst-case comparisons, linear / binary |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 524,288 | 4 | 4 | 4 / 3 |
| 64 | 524,288 | 289.5 | 38 | 64 / 7 |
| 1,024 | 131,072 | 472.5 | 4.5 | 1,024 / 11 |

The host was contended and the clock resolution was 1 ms. Times
varied substantially. For 1,024 rows the binary schedule ranged from
3 to 176 ms and the linear schedule from 172 to 824 ms. The comparison
counts are independent of machine speed. Both schedules evaluate
the same two constraints after locating the insertion point.

## Verification and reproduction

The library replayed 473/473 native obligations and passed 18/18 tests
and examples. The benchmark including its dependency replayed 530/530
and passed 21/21. Checked native, ASan and TSan agreed with the
interpreter. Test coverage was 114/122 library lines and 29/91 driver
lines. Separate timed runs executed the clock and output paths.
A disposable copy with nine changes to the rate comparison, cone,
radius, insertion point and five theorem conclusions left ten
obligations open. The worked example also ran in a separate consumer.

The locked build reproduced both the release executable and its Ofuda.
Independent verification against the source tree replayed all 530
objects without cache or search and reproduced the executable.
This was an unreviewed local stage S0 rehearsal with a trusted native
backend.

From the repository root, use the pinned Makoto 0.2 tools on PATH
and a disposable copy. The log check also rejects examples whose
observed result differs from a result admitted by the contract.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/envelope-fit
p="$out/envelope-fit"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/envelopefitbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```
