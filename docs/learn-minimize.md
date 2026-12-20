# How quickly can Learn find a satisfactory input?

**Measure the first input that meets a cost ceiling.** If that takes too
long, return the lowest cost actually observed within the budget. This
criterion works even when the global optimum is unknown. The
[calibration walkthrough](../examples/learn-minimize/README.md) uses a
128-bit setting and a signed pair of controls.

A range can be enormous and easy to search. Four evaluations suffice for
the shifted absolute-distance example below. A much smaller range can be
hopeless. Suppose a function is 1 everywhere except for a single uniformly
hidden 0 among N inputs. Until a hit, every query tells us only that one
point failed. With B distinct queries, the hit probability is
`min(B / N, 1)`. For a full `u128` and 64 queries that is 2⁻¹²².
No choice of model removes this limitation for arbitrary functions.

## Literature review, December 2026

This is a focused review of work on threshold attainment, adaptive
sampling and low-cost local search. The selection emphasizes 2024–2026
papers, with earlier work for the foundations. The setting here is a
deterministic program with exact integer inputs and a single integer cost.
The distinctions below matter when applying results from continuous,
noisy or expensive experiments to a compiler tool.

### What counts as success?

* [Cai, Gomes and Scarlett, ICML 2021](https://proceedings.mlr.press/v139/cai21c.html)
  studied how to find a single acceptable action with a known threshold.
  They found that methods designed for this objective could reach it sooner
  than standard optimization on their experiments. [Rouyer, Ortner and
  Auer, ICML 2026](https://proceedings.mlr.press/v306/rouyer26a.html)
  analyzed how proximity to a threshold complicates decisions under noise.
  An exact Makoto result settles the comparison in one call. The CLI uses
  the threshold for stopping. Its candidate order is independent of the
  threshold, so a run can be evaluated against multiple budgets.
* [Wilson, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/hash/b204de7078301292a8876a762eed3dcb-Abstract-Conference.html)
  studies stopping based on the probability of being within a tolerance of
  the optimum under a probabilistic model. That stronger question needs
  assumptions about unobserved values. Learn reports the measured output
  without attaching a confidence level or optimality gap.
* [Kinnunen et al., UAI 2026](https://proceedings.mlr.press/v337/kinnunen26a.html)
  prefer satisfactory inputs that remain acceptable under deployment
  perturbations. This matters for calibration. When small setting changes
  are expected, the objective can compute the worst cost over a specified
  neighborhood. The caller pays for the extra work inside that objective.
  A single nominal measurement only tests the requested setting.

### What should guide the next call?

* [Karantoumanis and Ploskas, Journal of Global Optimization 2025](https://link.springer.com/article/10.1007/s10898-025-01566-6)
  evaluated adaptive sampling added to derivative-free solvers on 594
  mixed-integer problems and GCC tuning. Their use of model error motivates
  reserving queries for regions poorly covered by observations. Learn uses
  normalized distance as a cheap measure of coverage. Large distance alone
  does not establish a prediction error.
* [Hvarfner, Hellsten and Nardi, ICML 2024](https://proceedings.mlr.press/v235/hvarfner24a.html)
  showed that scaling Gaussian process length scales with dimension can
  substantially improve high-dimensional optimization. [Papenmeier,
  Poloczek and Nardi, ICML 2025](https://proceedings.mlr.press/v267/papenmeier25a.html)
  linked failures to model initialization and found value in local search.
  [Tang, Kudva and Paulson, AISTATS 2026](https://proceedings.mlr.press/v300/tang26c.html)
  learn curvature in low-dimensional subspaces. Together these results
  argue for testing simple local models before fitting all interactions.
  For inexpensive calls, Learn tries a single coordinate at a time and
  occasionally changes several. A rotated cost surface tests a weakness of
  this choice. Joint models are worth comparing when each call is expensive.
* [Malherbe and Vayatis, ICML 2017](https://proceedings.mlr.press/v70/malherbe17a.html)
  analyze sequential optimization under a Lipschitz condition, a bound on
  how quickly the objective changes with distance. [Almasi, Anahideh and
  Rosenberger, Computational Optimization and Applications 2026](https://link.springer.com/article/10.1007/s10589-026-00824-x)
  study how distance metrics affect estimated lower bounds and candidate
  selection with sparse observations. Learn uses a slope estimated on the
  current line to suggest a query. An unseen discontinuity can violate the
  estimate, so no interval is permanently discarded by that calculation.
* [Papalexopoulos et al., ICML 2022](https://proceedings.mlr.press/v162/papalexopoulos22a.html)
  use a piecewise-linear neural network and mixed-integer programming to
  solve constrained discrete acquisition problems. This can help when
  explicit constraints dominate search. Solving the model's acquisition
  problem exactly can still leave the true objective poorly understood.
  Learn supports independent bounds and explicit candidate pools, avoiding
  a solver invocation between cheap calls.

These papers inform the design. Their convergence and sample-complexity
results depend on their assumptions and algorithms. The measurements below
test the particular heuristic implemented in Makoto.

## How the search works

1. The [command](../crates/kamotsu/src/commands/learn/minimize.rs) checks
   the package and the objective's executable closure. It maps each legal
   coordinate to an unsigned offset from its lower endpoint. For a signed
   output, the score is the exact offset from the return type's minimum.
   The caller sees the original signed values.
2. The [optimizer](../crates/makoto-learn/src/minimize.rs) tries the upper
   midpoint and the all-low and all-high corners. It never forms the product
   of the widths. Each call adds one input and its measured score to the
   model. The best input changes only on a strict improvement.
3. On a line through the best input, collect only points whose other
   coordinates match. Test missing endpoints. For a gap of width `w`
   between measured costs `a` and `b`, imagine descending from both ends
   at the same estimated rate `k`. Their lines cross at a distance
   `(w - |a - b| / k) / 2` from the cheaper end. The optimizer scores the
   predicted improvement across gaps. It rounds the slope using integers
   or their reciprocals and can bisect a gap when the crossing gives no
   progress. A local parabola through three neighboring observations can
   also propose a step on smooth objectives.
4. Periodically, or if a local proposal runs out, generate eight candidates
   across the box or by changing subsets of the current best input.
   A nearest-neighbor model predicts each candidate's cost. Selection
   favors low predicted costs and distance from measured points, with
   periodic pure exploration. Already queried inputs are skipped. A
   mixed-radix cursor can always produce an unseen point or detect
   exhaustion. On a supplied pool, start with row zero and update the
   nearest measured neighbor of every unused row after each call.
5. The interpreter evaluates every selected point. A failed call aborts.
   Only a measured hit, the output type minimum, exhaustion or the budget
   ends a successful search for a low value. With a requested ceiling,
   missing it produces a report and status 1.

The model uses floating point for distance and proposal scores and for
a parabolic displacement. It computes integer differences before conversion.
The domain, arguments, output ordering, threshold checks and final result
stay exact. Adjacent large integers remain distinct. A poor proposal can
waste a call but cannot manufacture a low result.

For B evaluations and D coordinates, box storage grows as O(BD). Scanning
the history and sorting the line samples gives a worst-case search cost
of O(B²(D + log B)) excluding objective calls. On P supplied rows, the
nearest-neighbor updates take O(BPD) work and the feature table takes
O(PD) space in addition to the actual data. A large pool with a cheap
objective can be faster to scan directly.

## Reuse from Rust

The library takes an arbitrary deterministic callback. Encode the input
and output as ordered offsets with lower bound zero. For signed data, do
the conversion in widened or unsigned arithmetic. The endpoint vector
contains inclusive maxima. A callback can capture other read-only data.

```rust
use makoto_learn::minimize::minimize;

let center = (1u128 << 127) + 123_456_789;
let run = minimize(&[u128::MAX], 16, Some(10), |x| {
    Ok(x[0].abs_diff(center))
}).unwrap();
assert!(run.value <= 10);
assert_eq!(run.input[0].abs_diff(center), run.value);
let estimate = run.model.predict(&[center + 50]);
assert!(estimate.is_some());
```

`predict` returns a nearest-neighbor estimate. `observations()` retains the
measured pairs in order. For structured data, pass feature rows to
`minimize_pool` and evaluate the original object by its supplied index.
The callback API relies on the caller for determinism and validity.
The CLI separately enforces Makoto's compiler checks.

## Results under a 64-call budget

Run the [benchmark](../crates/makoto-learn/examples/minimize.rs) from the
repository root.

```sh
cargo run --release --locked --offline -p makoto-learn --example minimize
```

Each family uses 64 reproducible shifts after one warm-up. Uniform random
search with replacement uses the same hidden shifts and the same budget.
Each method stops on its first hit. A miss costs 64 calls in the mean.
The benchmark also prints hits by 8 and 32 calls and median elapsed
nanoseconds per search, including the cheap Rust objective. It excludes
compilation, proof replay, interpreter overhead and post-run assertions.

| Problem and acceptance criterion | Hits by 16, Learn / random | Hits by 64, Learn / random | Mean calls, Learn / random |
| --- | ---: | ---: | ---: |
| Full `u128` absolute distance ≤ 2¹⁰⁸ | 64 / 0 | 64 / 0 | 4.00 / 64.00 |
| Three `u32` axes, sum of distances ≤ 2²⁷ | 58 / 0 | 64 / 1 | 13.12 / 63.69 |
| Two `u32` axes, rotated quadratic ≤ 2⁵⁵ | 7 / 1 | 64 / 4 | 31.81 / 62.17 |
| Four unequal wells on a `u32` ring, cost ≤ 2²³ | 64 / 5 | 64 / 12 | 11.72 / 57.25 |
| One hidden `u32` input, exact match | 0 / 0 | 0 / 0 | 64.00 / 64.00 |

The thresholds are in each objective's own units. The rotated quadratic
uses `(dx + dy)² + 4(dx − dy)²`. The four wells are equally spaced but
only the deepest can meet the target. The absolute-distance family is a
particularly favorable match to the line model. Varying shifts within five
families gives a regression benchmark, with limited evidence about other
objectives. The comparison covers one baseline and no learned baseline.

### Time per search

On an Apple M2 Ultra with rustc 1.95.0 in release mode, the median of
seven runs of the benchmark's reported medians gave the following times.
The machine was shared, so use these measurements as an indication of
scale. Rerun on the intended hardware and objective.

| Problem | Learn, µs | Uniform random, µs |
| --- | ---: | ---: |
| Absolute distance | 0.58 | 0.17 |
| Three axes | 4.27 | 0.38 |
| Rotated quadratic | 17.27 | 0.29 |
| Four wells | 4.67 | 0.38 |
| Hidden input | 87.54 | 0.13 |

Random sampling finished its budget faster on these cheap objectives.
Those times include runs that **never found a satisfactory input**.
Learn's advantage here is the probability of meeting the target within
the call budget. For costly objectives, compare total elapsed time to a
hit and the proportion of runs that hit, keeping failures visible.

The [Makoto examples](../examples/learn-minimize/README.md) measure a
different workload. With `KAMOTSU_EVIDENCE_CACHE=off`, one warm-up and 11
timed CLI invocations per case, the median elapsed times were 60.7 ms for
`level` and 64.5 ms for `alignment`. Each invocation includes process
startup, package checks, fresh proof search and replay of all 29 obligations
and the interpreted search. The objectives took 4 and 10 queries respectively.
For a caller already holding a checked objective, the Rust API avoids
restarting the driver for each search.

### Reproduce the checks

```sh
cargo test --release --locked --offline -p makoto-learn
cargo test --release --locked --offline -p kamotsu --lib commands::learn
cargo test --release --locked --offline -p kamotsu --test learn
```

The interpreter also runs all six calibration tests and examples.
The native test harness skips the two specification examples with inputs
above `i128::MAX` (K0506). The direct `full_scale` test exercises both of
those settings and the two endpoints in generated code. The minimizer
uses interpreted execution for its measurements.
