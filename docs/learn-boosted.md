# Benchmarking boosted shallow integer trees

Use [boosted trees](learn.md#combine-shallow-integer-trees) when a result
adds several independent threshold effects. On a six-sensor count, the
previous size-ranked winner used a 4,915-byte Makoto function body. The
new winner used **353 bytes**. When trained only on even counts, it also
predicted all 2,048 odd-count examples correctly. A single tree missed
every one of them.

The main counterexample was absolute distance. A ReLU represented it
in 136 bytes, compared with 596 for the ensemble. Automatic selection
kept the ReLU. The specialized families remain useful.

## Held-out combinations

The [Makoto study](../toolchain/learn/boosted/study.mkt) enumerates
the 4,096 readings of six sensors with values 0 through 3. A sensor is
high if it reads at least 2. For each held-out task it trains on the
2,048 readings with an even number of high sensors. The other half
contains 32 entire high/low patterns absent from training. Each individual
sensor still covers every value in both halves.

Both automatic searches rank by size. The earlier ranking excludes
boosted proposals, which are appended after the existing candidates.
The benchmark also requests affine, tree, error-tree, ReLU, deep and
boosted models individually. Every number below comes from integer
predictions after refitting. The sample limit applies to observations.
The unseen rows never participate in fitting, selection or refitting.

The [search](../toolchain/learn/boosted/trials.mkt) fits each family once
on the shuffled training prefix and again on all supplied readings. It
reserves the last fifth of the permutation for validation before refitting.
The [ensemble](../toolchain/learn/boosted/ensemble.mkt) saves independent
snapshots at two, four and eight stages for both depth limits. The direct
request can return a single tree. Automatic selection considers an
ensemble only when at least two trees survive quantization.

| Task | Allowed error | Previous exact | Boosted exact | Worst error before → after | Total error before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Count high sensors | 0 | 0 | 2,048 | 1 → 0 | 2,048 → 0 |
| Signed weighted steps | 0 | 0 | 2,048 | 2 → 0 | 4,096 → 0 |
| Three pair interactions | 0 | 1,280 | 2,048 | 1 → 0 | 768 → 0 |
| Count with ±1 perturbations | 1 | 0 | 0 | 3 → 1 | 4,096 → 2,048 |

All four previous winners were single trees. The updated search chose
six stumps for each count and the signed steps, and three depth-two trees
for the interactions. Both versions fit all training rows exactly on the
first three tasks. On the perturbed count, both missed each training
label by one. The ensemble learned the central value on the unseen rows.
This result is specific to the synthetic split. It gives no general
guarantee on future inputs.

The two searches also agreed on all five controls. The winners were an
affine model for a linear formula, ReLU for absolute distance and a binary
gate, a deep model for the maximum of three readings, and a tree for
three-way parity. Boosting alone found no exact fit for the linear,
maximum or parity tasks within its limits. A depth-two tree can only
express terms involving at most two inputs along each path. Summing such
trees cannot express an unclipped three-way parity interaction.

The separate [whole-word residual learner](../crates/makoto-learn/native/residual/README.md)
accepts unsigned labels. Its [driver](../examples/learn-general/boosted_residual.py)
uses the same six-sensor count grids, 12 signal slots, 256 terms, 3,072
predicates and minimum support one. It passed a single-sensor control,
then stopped with status 1 on both count tasks. It could find no eligible
group for the next correction, leaving 3,392 of 4,096 and 1,856 of 2,048
training errors, respectively. It published no predictor for those tasks.

## Generated programs

The [CLI benchmark](../examples/learn-general/boosted.py) compares frozen
release builds `4008672e` (including error-bounded trees and sequence folds)
and `b87f111b` (with boosting). It holds the input rows, teacher and
contracts fixed, uses zero error and disables the evidence cache. It
requests each family directly and also compares both automatic selectors
with static latency and size ranking. Each run accepted 32 of 35 fits.
ReLU had no exact fit for the two six-sensor cases or the pair interactions.
The published packages passed 1,002 proof obligations with zero assumptions
per run. The contracts bound the result on the grid. The driver separately
checks native predictions against Python formulas and records held-out errors.
The benchmark snapshot predates a reporting-only change to the separate
wide-record path. These workloads all use the ordinary numeric path.

The table compares `--architecture auto --optimize size` across builds.
The size is the formatted function body, including braces. The standalone
study ranks by the bytes of the standardized statements and expression.
For the full count these total 2,020 bytes for the single tree and 243
for the six stumps. The standalone study measures neither proofs nor
execution time.

| Workload | Winner before → after | Body bytes | Proof obligations | Optimized batch speedup | Inlining and vectorization off |
| --- | --- | ---: | ---: | ---: | ---: |
| Three sensors | Tree → boosted | 411 → 179 | 20 → 18 | 2.02× | 0.83× |
| Six sensors | Tree → boosted | 4,915 → 353 | 79 → 27 | 88.26× | 0.96× |
| Six sensors, even counts for training | Tree → boosted | 1,867 → 353 | 39 → 27 | 57.90× | 0.97× |
| Two signed pair interactions | Tree → boosted | 412 → 259 | 20 → 18 | 74.84× | 0.93× |
| Absolute distance | ReLU → ReLU | 136 → 136 | 21 → 21 | 1.01× | 1.00× |

**The large speedups apply to vectorized batches.** On the full six-sensor
grid the size-ranked comparison measured 8.455 versus 0.101 ns per row.
Clang's loop diagnostics confirmed a vector width of 16 for the new
prediction loop. The old single-tree loop stayed scalar. Disabling
inlining and both vectorizers removed the large gains. The machine was
under heavy load, with a one-minute load average of 112 on 24 CPUs at the
start of the optimized run. Even two calls to identical code showed
substantial timing variation in the scalar control. These results do
not establish a speedup for an individual call.

Direct family comparisons also depend on the task. On the three-sensor
count the boosted model beat the single tree by 1.47× and ReLU by 22.50×
in the optimized batches. For absolute distance, the direct ReLU versus
boosted comparison measured 0.090 versus 6.483 ns per row. The smaller
ReLU won. This is why the ensemble competes with the other fitters.

### Which objective to use

* **Size** picked six stumps for the full sensor count. The entire CLI
  command took 6.26 seconds before and 2.15 seconds after in this run.
* **Static latency** preferred the single tree in both automatic searches.
  It estimates 18 operations along its longest path, compared with 23
  for six stumps and five additions. When forced to use `boosted` it chose
  three depth-two trees, a 529-byte body. This direct comparison measured
  51.82× the throughput of the old tree on optimized batches. The same
  ensemble took 0.151 ns per row against 0.087 for its handwritten teacher
  in a separate paired measurement.
* **Native selection**, the default for latency on these teachers,
  measured the verified candidates. In a separate run it chose three
  depth-two trees on the full grid and six stumps on the even-count split.
  Trying more candidates took longer. The full-grid learn command went
  from 6.23 to 9.16 seconds. The winner can change between runs.

## Reproduce

Run the standalone study from the repository root with a
[bootstrapped seed](../toolchain/README.md#start-without-rust).
The [check](../toolchain/learn/boosted/check.sh) runs an
[independent fit](../toolchain/learn/boosted/reference.mkt) on small grids
and compares all 80 CSV rows with the [regression report](../toolchain/learn/boosted/expected.csv).
Set `SANITIZE=1` for address and undefined behavior checks.

```sh
sh toolchain/learn/boosted/check.sh target/toolchain/makoto-seed
```

For the separate historical CLI comparison, set `before` to the saved
pre-boosting Kamotsu executable and `tools` to the directory containing
the matching post-boosting Kamotsu and Makotoc executables. Keep both
builds and their source trees fixed.

```sh
work=$(mktemp -d)
python3 -B examples/learn-general/boosted.py --baseline "$before" \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$work/native.json"
python3 -B examples/learn-general/boosted.py --baseline "$before" \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --scalar --report "$work/scalar.json"
python3 -B examples/learn-general/boosted_residual.py --makotoc "$tools/makotoc"
```

The native runs used an Apple M2 Ultra and Apple Clang 21.0.0. Both
versions use the same C backend. Each measurement uses 40 paired batches
of 262,144 shuffled rows in separate input columns, after four warmups.
The batch order is balanced and every result is checked. Speedups are
medians of paired time ratios. The ordinary build uses `-O3`. The scalar
control adds `-fno-vectorize -fno-slp-vectorize -fno-inline`. To inspect
Clang's decisions, add `-Rpass=loop-vectorize -Rpass-missed=loop-vectorize`
to the driver’s Clang command and inspect the remarks for `batch_preview`.
