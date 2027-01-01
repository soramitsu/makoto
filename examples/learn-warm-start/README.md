# Learn the starting point of a search

[`x::y`](src/x.mkt) starts at zero and increases a setting by one or two
until the residual falls to the requested target. For input 200, target 30
allows a setting of 170. A tighter target of 5 needs at least 195. The
[contract](src/x.spec.mkt) accepts any setting that meets the threshold.

Run these commands from the repository root. The learner generates the
input pairs, runs the original search and writes a new checked package.

Use Kamotsu from this checkout. If you already have it on `PATH`, skip
the [local build](../../docs/learn.md#try-an-example) below.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
export PATH="$PWD/target/makoto/bin:$PATH"
```

Train the predictor and run the new package's tests.

```sh
out="$(mktemp -d)/learned"
kamotsu --package examples/learn-warm-start learn --item x::y --warm-start --out "$out"
kamotsu --package "$out" test
cat "$out/src/x.mkt"
```

Call `x::y_learned(input, target)` in the new package. You can still call
`x::y` for comparison. The generated function uses a private predictor and
the original loop. Its proof must establish the same postcondition for
every legal call. The return value may differ from the original when
several settings meet the threshold.

## What the learner tries

The default sample of 256 pairs leaves 204 for fitting and 52 for
selection. Each trial combines a numeric predictor with a way of using it.

| Strategy | How the loop starts |
| --- | --- |
| `direct` | Initialize the mutable candidate from the predictor. |
| `bounded` | Clamp the prediction to simple bounds such as `candidate <= input` when stated as loop invariants over matching integer types. |
| `guarded` | Check the prediction against the real guard, restoring the original starting point on a miss. |
| `cold-first` | Try the original guess first. If it already meets the target, skip prediction. Otherwise start from the prediction. |

The last two also apply recognized bounds to predictions. Each rewritten
loop keeps its updates, invariants, stopping condition and termination
measure. A failed proof excludes that rewrite.

## Reading the measurements

Native selection times the original and the rewritten function on each
selection input. Each of 16 pairs times repeated calls to one function
and then the other, alternating the order. The benchmark checks both
results against the interpreter. Each input contributes its median time
per call to the average. Timings vary with the host and workload.
For a deterministic comparison based on interpreter work, add
`--selection static`.

In `learn.json`, look at `model.strategy`, `model.seed.family` and
`validation.selection_rows`. The rows show where paying for a prediction
helps and where the original is already fast. Selection favors the lowest
average among verified improvements. A run that finds none writes no package.

For real workloads, `--inputs FILE` takes distinct argument rows in
parameter order. Keep the target in each row and let the original search
supply the answers. See the [supported loop forms and options](../../docs/learn.md#learn-a-starting-point).
