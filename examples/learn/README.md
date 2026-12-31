# Learning a channel conversion and a search index

This Makoto 0.1 library starts with two exact functions and two wrappers that call
them. A learner fits an integer divisor for each wrapper and writes a new
checked source package. The original functions remain available for comparison
and fallback. Applications run ordinary Makoto code with no training step.

## Inspect the generated functions

Run these commands from the repository root. The [Makoto learner](../../toolchain/learn/general/learn.sh)
fits the channel conversion with the [self-hosted tools](../../toolchain/README.md)
and a C11 compiler. The search index still needs the Rust package manager and its
[native prerequisites](../../README.md#build-from-source).

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/general/learn.sh examples/learn \
  --item tone::exact --as tone::preview --max-error 1 \
  --compare --out "$out/tone"

export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --locked --release -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
"$tools/kamotsu" --package "$out/tone" learn \
  --item search::binary_search --as search::lookup --keys examples/learn/keys.json \
  --optimize latency --out "$out/both"
"$tools/kamotsu" --package "$out/both" test --native
cat "$out/both/src/tone.mkt" "$out/both/src/search.mkt"
cat "$out/tone/learn.json" "$out/both/learn.json"
```

Each output directory must be new. The second command reads the first output,
so the final library contains both fitted functions. The two `learn.json` files
describe their respective fits.

## Use your own functions

Start with an editable standalone package without dependencies, a source pin
or a generator. Use `--item` for a total, pure reference function
with a contract. Omit `--as` to add a function
with the suffix `_learned` to the output package. To choose a name, pass
`--as` with a fresh name in the same module. To specify the contract
yourself, use the name of a second checked function with the same signature.
For [labeled examples](../../docs/learn.md#learn-from-input-and-output-examples)
you can start directly from a JSON file without a reference function.

These two examples use specialized models. See the
[learning guide](../../docs/learn.md) for automatic selection across affine
models, decision trees and ReLU networks, including record and array inputs.

* **`--max-error N --architecture scale`** accepts `fn(u16) -> u8` with no preconditions and an
  absolute error limit. This is the default for this signature. The learner executes the teacher on every
  input, fits `floor(x / d)` for `256 <= d <= 65535`, then compares the actual
  candidate with all 65,536 teacher outputs. Among feasible divisors the
  fitter prefers powers of two, then less total absolute error, then smaller
  divisors. A budget of zero asks for exact agreement within this family.
* **`--keys FILE`** accepts `fn(&[u32], u32) -> Option<usize>` with matching
  preconditions and postconditions. Supply a JSON array of 1 to 65,535 sorted
  unsigned 32-bit keys, up to 1 MiB. Each unique key labels its zero-based
  position in the full table. The fitter chooses the smallest positive `u32`
  divisor that maximizes correct predictions. At least one prediction must
  succeed. For a runtime comparison Kamotsu queries both implementations on
  the first 32 entries (or the entire shorter slice), using those keys plus
  zero and `u32::MAX`. The proof covers the declared contract for all legal
  inputs. Specify sortedness and correct membership explicitly as in
  [search.spec.mkt](src/search.spec.mkt). Weak contracts can allow different
  results outside the probes.

`--optimize latency` is the default and uses the preferences above. Both
commands propose one candidate in these specialized modes. Add
`--architecture auto` to the channel command to compare the other families.
The Makoto learner runs the finished conversion on all 65,536 inputs with
contract checks. `kamotsu` replays a proof of the lookup and measures it
against the teacher with Clang. Use `--selection static` to skip that timing.
If a fit is impossible or a check fails, nothing is published.
The numeric budget is an additional check. Any stronger postcondition you
wrote still applies.

The rest of this section describes the `--keys` command. Paths passed to `--keys` and `--out` are relative to the working directory.
By default the output is `target/learn/M-G` under the selected package for
`--as M::G`. The output contains the source inventory with the selected body
replaced. It omits the old `Kamotsu.lock`, so the manifest or default selects
the proof profile for that package. `--expect-review DIGEST` pins the sealed
specification on both sides. The `makoto.learn.v1` report records source and
teacher identities, the selected divisor, proof counts and validation results.
Interpreter steps cover the inputs compared above. The native benchmark
below uses a wider workload than the selection probes.

## What these examples learn

**Channel conversion.** The [contract](src/tone.spec.mkt) requires `exact` to
round each 16-bit channel to the nearest 8-bit level. `preview` may differ by
one level. Integer division by 256 satisfies this bound. For input 129 the
exact result is 1 and the preview is 0. A caller needing exact rounding should
continue using `exact`.

**Search.** The [contract](src/search.spec.mkt) requires a matching index or
absence for any sorted slice of `u32` keys. The [training table](keys.json)
makes 1,000 the unique divisor predicting every rank. At rank zero the key
999 requires a divisor greater than 999. At rank one the key 1,000 requires
a divisor at most 1,000. The candidate checks the predicted index, key and
neighbors. Any miss, out-of-range index or duplicate goes to the original
[binary search](src/search.mkt). The contract permits any matching
duplicate. The benchmark also checks that the teacher's choice is preserved
when the predicted position falls on either end of a duplicate run.

## Run the Rust tests

```sh
cargo test --locked --release -p makoto-learn
cargo test --locked --release -p kamotsu --test learn
```

## Measure native throughput

With jq and Clang on a supported macOS or Linux host, use the same
`tools` and `out` variables as above.

```sh
examples/learn/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/timings.json"
```

[The benchmark](benchmark.sh) learns both functions with `kamotsu` in temporary
directories, checks the manifest and contracts for changes and runs the
native tests. In separate copies it requires the checker to reject a preview
divisor of 260 and a lookup that always reports absence. It compiles both
sides together from `makotoc emit-c --library --release` and [batch loops](bench.c)
using Clang at `-O3`. This is a stage S0 source check and a native experiment.
The proofs do not cover the C harness, machine code or timings.

* The channel batch repeats the complete input domain 16 times. Each of the
  65,536 input values is checked against an independent rounding formula.
* Each search batch runs 32,768 queries on a separate 65,535-key table with
  one random key per interval. Regular intervals span 1,000 units. The
  shifted case uses 1,100. Absent queries use a reserved gap after each key.
  The all-hit case favors direct prediction. When all keys miss, each lookup
  pays for prediction and fallback.

The harness checks each output batch outside the timer. It discards four
warmup pairs, then measures 40 pairs with balanced, shuffled execution order.
Use `--trials 4` for a quick smoke test. Each row reports median nanoseconds
per item for each side, the median of the paired exact/learned time ratios,
and how often the learned function was faster. A ratio below one means a
slowdown. Timings include the native call and any fallback. They exclude
fitting, proof replay, compilation and input preparation. The script measures
each `learn` invocation separately, including startup, proof replay, tests and
publication. Those one-time costs depend on the local proof cache. The optional
JSON report includes both fit reports, command times, the host and Clang
version, and raw batch times in exact/learned order. In `first_side`, zero
indicates exact ran first.
