# Learning two-channel linear recurrences

The native Makoto library `recurrence` fits both channels of a loop at
once. It handles trajectories such as Fibonacci numbers and alternating
powers of two, where the sequence can grow without bound and has no fixed
polynomial degree. It also handles oscillations.

A teacher updates two signed integer states simultaneously with a fixed
integer matrix. The learner sees consecutive state pairs, then proposes a
single recurrence shared by both coordinates.

```text
teacher    x' = p x + q y          y' = r x + s y
model      V(n+2) = a V(n+1) + b V(n)            V = (x, y)
```

The model stores its first two states and the integer coefficients a and
b. The [implementation](src/seq.mkt), [contracts](src/seq.spec.mkt)
and [proofs](src/seq.proof.mkt) have no package dependencies.

## Example

For Fibonacci, the two learned coefficients are both one. In a caller
that returns `bool`, the following checks the teacher and predicts an
unseen pair.

```makoto
let teacher = seq::Teacher { p: 0, q: 1, r: 1, s: 1 };
let init = seq::State { x: 0, y: 1 };
let trace = [init, seq::State { x: 1, y: 1 }, seq::State { x: 1, y: 2 },
             seq::State { x: 2, y: 3 }, seq::State { x: 3, y: 5 }];
let model = match seq::discover(teacher, init, &trace) {
    Some(m) => m,
    None => { return false; },
};
match seq::forecast(model, 10) {
    Some(z) => z.x == 55 && z.y == 89,
    None => false,
}
```

The package name is `recurrence` and its public module is `seq`. The
[benchmark manifest](bench/Kamotsu.toml) shows how to depend on the library.

| Function | Guarantee on success |
| --- | --- |
| `learn(trace)` | The model reproduces every observation, including holdouts. |
| `proves(t, init, m)` | The proposed model satisfies the all-count induction conditions for this teacher and initial state. |
| `discover(t, init, trace)` | Both the trace and teacher checks succeeded. |
| `run(t, init, n)` | Execute n teacher steps, reading each pair before writing either coordinate. |
| `iterative(m, n)` | Evaluate the model one term at a time. |
| `forecast(m, n)` | Evaluate the supplied model by skipping steps. |
| `certified(t, init, m, n)` | Recheck the certificate, then forecast with a direct postcondition against the teacher. |

## Learning and proof

Write u, v and w for the first three consecutive pairs, beginning at
count zero. The proposal solves `w = a v + b u` with signed determinants.
For `D = det(v,u) ≠ 0`, it uses `a = det(w,u)/D` and `b = det(v,w)/D`.
Both divisions must be exact. With collinear seeds the learner tries
the first-order model `v = a u`, checking both components and choosing
`b = 0`. It rejects an all-zero initial pair because this cannot
identify a rate. At least one further pair must be held out. Replay
checks every observation in a single forward pass and rejects a wrong
coordinate at any position.

Trace agreement alone has a finite scope. To prove agreement at unseen
counts, `proves` independently checks that u is the specified initial
state and that the teacher matrix M satisfies

```text
M u = v
M v = a v + b u
```

By linearity, `M(a v + b u) = a M v + b M u`. The same two conditions
therefore hold with the next pair of states. The `induction` lemma
proves equality in both coordinates for every nonnegative integer count.
It does not assume that the proposal used the correct fitting algorithm
or that u and v are linearly independent. For example, the matrix with
rows `[-1,1]` and `[1,-1]` sends `[1,-1]` to `[-2,2]`. The learner
chooses `a = −2`, `b = 0` and certifies the signed exponential along
this trajectory.

## Fast forecasts and limits

A one-step shift changes the two seeds to `(v, a v + b u)`. When
the count is even and greater than two, the `halve` lemma allows the
evaluator to keep every other state and halve the remaining count.

```text
new seeds          (u, a v + b u)
new coefficients   (a² + 2b, −b²)
```

This takes logarithmically many updates and constant space. For `a = 0`
and `b = ±1`, the `period` lemma proves the starting pair repeats after
four steps. The evaluator then reduces the count modulo four. The native
benchmark checks this path even at `usize::MAX`.

The guarantees cover homogeneous, time-independent two-channel integer
linear teachers. Each certificate concerns one initial pair. Other starting
states need their own check. A successful forecast equals the mathematical
model, and a successful certified forecast equals the mathematical teacher.
Mathematical counts and values are unbounded in these proofs. Executable
counts use `usize`, while coefficients, states and intermediate arithmetic
use signed `i128`. Out-of-range products, sums or determinants can cause
rejection, even if later cancellation would have given a representable
result. The teacher, direct recurrence and jump algorithm can therefore
fail at different counts. Division rejects zero divisors and the minimum
integer divided by minus one.

## Reproduction

Run from the repository root with Makoto 0.2 tools on your path.
The temporary directory keeps build artifacts and generated locks out
of the source tree.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
out="$(mktemp -d)"
b="$out/bench"
mkdir -p "$b"
cp -R examples/learn-recurrence/Kamotsu.toml examples/learn-recurrence/src "$out/"
cp -R examples/learn-recurrence/bench/Kamotsu.toml examples/learn-recurrence/bench/src "$b/"
kamotsu --package "$out" check
kamotsu --package "$out" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/recbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The library replayed 282 of 282 obligations. All 23 tests and examples
agreed in the interpreter, checked native, ASan and TSan builds. Line
coverage was 166 out of 166 executable lines. Independent S0 verification
replayed all 331 benchmark obligations and reproduced the executable. The
locked build reproduced both the executable and the Ofuda byte for byte.
The local `--unreviewed` policy uses the trusted native backend without
independent approval of the specification.

Five proof mutations in separate scratch copies were rejected with K0201.
They omitted replay, ignored the second coordinate when checking the
teacher, changed the sign of the doubled lag coefficient, replaced
`a² + 2b` by `a² + b` in the stride identity, and reduced the four-step
period to two.

## Native benchmark

The [driver](bench/src/main.mkt) creates five state pairs independently
for each fixture. It checks that a corrupt final holdout is rejected,
then validates the discovered coefficients, teacher, one-step recurrence,
jump and certified jump against independent formulas from zero through
the largest timed count. It checks the rotation at `usize::MAX` and
requires both Fibonacci paths to reject count 185 on overflow.

| Fixture | Matrix rows | Initial pair | Learned (a, b) | Independent oracle |
| --- | --- | --- | --- | --- |
| Fibonacci | (0, 1), (1, 1) | (0, 1) | (1, 1) | F(n), F(n+1) |
| Signed | (−1, 1), (1, −1) | (1, −1) | (−2, 0) | (−2)ⁿ, −(−2)ⁿ |
| Matrix | (2, 1), (1, 1) | (1, 1) | (3, −1) | F(2n+2), F(2n+1) |
| Rotation | (0, −1), (1, 0) | (2, 3) | (0, −1) | Four explicit pairs |

Each experiment alternates which side runs first over 16 pairs. Both
sides consume identical pseudorandom queries and fold the high and low
bits of both coordinates into a checksum. The teacher and step baselines
start from the beginning for each query. Refit repeats learning, replay,
certification and prediction. Verify checks the supplied model before
each prediction. Jump reuses the model checked in preflight.

Median batch times in milliseconds on macOS arm64 were as follows.

| Fixture | Baseline | Counts | Calls per method | Baseline ms | Jump ms | Jump faster |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Fibonacci | Teacher | 88–95 | 65,536 | 242 | 15.5 | 16/16 |
| Fibonacci | Step | 88–95 | 65,536 | 230 | 13 | 15/16 |
| Signed | Teacher | 96–103 | 65,536 | 433.5 | 62.5 | 16/16 |
| Matrix | Teacher | 64–71 | 65,536 | 224.5 | 47.5 | 16/16 |
| Rotation | Teacher | 16–23 | 524,288 | 387.5 | 9 | 16/16 |
| Fibonacci | Refit | 88–95 | 131,072 | 124.5 | 87 | 11/16 |
| Fibonacci | Verify | 88–95 | 131,072 | 115 | 122.5 | 9/16 |
| Fibonacci | Teacher | 0–7 | 262,144 | 16 | 13.5 | 9/16 |

All 128 pairs agreed on checksums. Jump won 108 pairs, tied once and
lost 19. Against direct teachers it won all 64 longer comparisons, while
very short queries were less conclusive. Host contention was substantial.
The process received about 22% of one CPU. The two identical Fibonacci
jump workloads at 131,072 calls had medians of 87 and 122.5 ms. These
measurements cannot reliably resolve small differences such as the cost
of rechecking the two transition equations. Rerun on the target machine
before choosing a crossover.
