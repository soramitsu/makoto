# Learned feedback for a runtime number of channels

Use `channels` when the valid joint states are a sparse set of signed
vectors. Supply the width at runtime. Each teacher row can depend on
every old channel and changes the entire state at once. The teacher
can implement arbitrary nonlinear, discontinuous or table-driven
updates on the supplied finite domain.

The library needs no heap allocation or I/O. It reuses
[the parent learner](../README.md) for evidence checks and cycle
compilation. The shape parameter passed to that learner is one because
each vector already has a single dictionary key.

## A three-channel trace

Take the states A = (0,0,−1), B = (0,1,1) and C = (1,0,1).
For an old vector (x,y,z), choose the following simultaneous outputs.

* Set the next x to one if y is one and z is positive, else zero.
* Set the next y to one if x is one or z is negative, else zero.
* Set the next z to one if x and y differ or z is negative, else −1.

This sends A to B, B to C and C to B. On C, using the new x too
early would give the wrong y.

The trace supplies a sample for every state, including the transient A.
The period is two and the first channel at step one billion is one.

```makoto
use orbits::Edge;

fn predict(n: usize, c: usize) -> Option<i64> {
    let d = [0i64,0,-1, 0,1,1, 1,0,1];
    let y = [0i64,1,1, 1,0,1, 0,1,1];
    let data = [0i64,0,-1, 0,1,1, 1,0,1, 0,1,1];
    let mut keys = [0usize;4];
    let mut log = [Edge {before:0,after:0};3];
    let mut model = [0usize;3];
    let mut scratch = [0usize;3];
    let mut path = [0usize;3];
    let ok = channels::encode(&d,3,3,&data,&mut keys);
    if !ok { return None; }
    let linked = orbits::transitions(&keys,&mut log);
    if !linked { return None; }
    let fit = channels::learn(&d,3,&log,&mut model,&mut scratch);
    if !fit { return None; }
    let o = channels::prepare(&d,&y,3,&model,0,&mut path,&mut scratch);
    if o.size == 0 { return None; }
    channels::forecast(&d,3,&path,o,n,c)
}
```

For a series of forecasts, keep the setup through `prepare` outside
the query loop. Keep the dictionary, width, teacher, model, start, path
and orbit unchanged. The path entries are dictionary keys. Use
`orbits::forecast(&path,o,n)` once for an entire row and read its
contiguous W values. A single channel or row key costs O(1) at any
machine count. Copying all W output values costs O(W).

## Input and failure conventions

Let S be the number of distinct states, W the width, T the number of
observed vectors and E the number of edges. S and W are positive.
The [API](src/channels.spec.mkt) uses zero-based rows and channels.

| Operation | Meaning |
| --- | --- |
| `dictionary(d,w,count)` | Check that S = count rows of W signed 64-bit values are in strictly increasing lexicographic order. The flat length must equal S × W. |
| `locate` | Binary search a previously checked dictionary for one vector. Returns the row or `usize::MAX`. It checks shape and the full matched vector. Validate sorting once before repeated queries. |
| `encode` | Validate the dictionary, then write T keys for T whole vectors. On any missing vector or shape error discard the output, which may contain a written prefix. |
| `orbits::transitions` | Convert each trace of length T ≥ 2 into T−1 edges. Concatenate only real edges from separate traces. |
| `learn` | Check every observed edge and require a sample for each old key. Repeated identical observations are accepted. Invalid keys, conflicting samples, omissions or malformed dimensions preserve the old model. Witness scratch may change. |
| `prepare` | Check an independent S × W output table indexed by the old key, including unreachable states. Compile the path from the chosen start. Reject any disagreement, out-of-domain output or invalid workspace with a zero-size orbit. |
| `run` | Iterate the learned table in O(n) time. An invalid start or visited destination returns `usize::MAX`. |
| `forecast` | Read one coordinate of a previously prepared orbit. Returns `None` on invalid descriptor, channel or out-of-bounds row. It cannot detect a changed path or teacher. |
| `certified` | Prepare again and return a coordinate, or `None` on failure. Use this if the underlying arrays may have changed. |

The S-word witness array may be reused as scratch during preparation.
The model and path each take S words. Storage depends on the number of
listed states and their width. The Cartesian product is never constructed.
Encoding costs O(SW + TW log(S+1)), learning O(SW + E), and checking
and compilation O(SW log(S+1)). The
library uses iterative loops for vector comparisons, binary search,
learning, compilation and inference.

## Proof boundary

The [proofs](src/channels.proof.mkt) relate the optimized path to a
teacher that takes only the dictionary, signed output vectors, layout,
starting key and count. It resolves each complete output vector to its
next key using lexicographic search. A successful certificate proves
every row agrees with that search and matches every output coordinate.

* `everywhere` proves the learned and teacher keys agree at every
  nonnegative mathematical count from every valid start.
* `simultaneous` proves that every coordinate after a positive number
  of updates equals that coordinate of the independent output row
  selected by the **previous** teacher state.
* `exact` uses adjacent hops and the closing edge to prove that
  the compiled path returns the same key after arbitrarily many
  periods. The executable accepts counts through `usize::MAX`.
* The `certified` postcondition gives the initial coordinate at zero
  and the corresponding teacher output at positive counts.

These are soundness statements for successful checks. Supplied outputs
must represent the intended time-independent teacher. If a process
uses additional hidden state, include it in the vectors. Predictions on
unseen trajectories are covered when their rows are in the certified
domain. Missing old states, unseen vectors outside the dictionary, and
infinite domains have no such guarantee.

## Reproduce from the repository root

Use Makoto 0.2 with the tools on PATH. A temporary copy preserves both
relative dependencies while keeping local evidence out of the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-feedback
lib="$out/many"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/"
cp -R "$pkg/many/Kamotsu.toml" "$pkg/many/src" "$lib/"
cp -R "$pkg/many/bench/Kamotsu.toml" "$pkg/many/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/proof.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
bin="$b/target/release/vectorsbench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
wc -l "$out"/timings.*
```

Local `makoto-linear/4` replay accepted all 1,003 library obligations.
The interpreter, native code, AddressSanitizer and ThreadSanitizer
agreed on all 114 examples, including 53 specific to this package.
Coverage reached all 90 executable lines of `src/channels.mkt`.
Three individual scratch mutations failed proof with `K0201`. They
allowed duplicate dictionary rows, removed comparison against the
teacher, or always read the first channel.

Independent verification regenerated and replayed all 1,190 benchmark
obligations without search or cache. This was an unreviewed local
release with a trusted stage S0 backend on macOS ARM64.
The locked rebuild reproduced both files byte for byte. The file
digests below were computed with `shasum -a 256`.

```text
650987058b72469224731de15d357e0b95808fbbe7838bccea496a8cb312604d  vectorsbench
40d6a0a66b28cef7ecb8a851c27bf8918f5146e73b226eaedc3d4c91710ebee0  vectorsbench.ofuda
```

## Native measurements

The [driver](bench/src/main.mkt) uses 128 valid states with 3, 8 or
32 channels. The first two give a group and a shifted counter. All
remaining signed control signals jointly determine the carry. A
threshold changes a quadratic rule to a negative product. Observed
vectors come from rank order. A separate teacher reads the old vector
and computes its next values. The driver learns from 129 observations,
checks all teacher outputs and compares every channel with an independent
rank formula at counts 0–255 and the last eight machine counts.

Each comparison measures the same eight queries with alternating run
order and varying requested channels. Batches repeat the window to
obtain measurable durations. Weighted checksums must match after
normalizing by the number of calls. The direct baseline follows the
learned state table one step at a time. The recheck baseline validates
the full teacher and prepares the path before every query. Cached
forecasts reuse one previously checked path.

Each row summarizes 48 paired measurements over three runs under a
512 KiB stack limit. The cached batch uses 4,194,304 calls. The two
time columns show median batch durations in milliseconds. The ratio is
the median of the paired per-query time ratios, computed as
`(baseline_ms / baseline_calls) / (cached_ms / cached_calls)`.
Values above one favor reuse.

| Baseline | Width | Period | Steps | Baseline calls | Baseline ms | Cached ms | Ratio | Cached wins |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 3 | 128 | 0–7 | 4,194,304 | 62.5 | 39.5 | 1.38× | 28/48 |
| Direct | 3 | 128 | 124–131 | 131,072 | 156.5 | 55.5 | 103× | 48/48 |
| Direct | 3 | 128 | 65,536–65,543 | 256 | 222 | 37.5 | 63,082× | 48/48 |
| Direct | 8 | 63 | 65,536–65,543 | 256 | 205 | 75 | 34,422× | 48/48 |
| Direct | 32 | 1 | 65,536–65,543 | 256 | 36 | 12 | 20,480× | 48/48 |
| Recheck | 3 | 128 | Last eight | 2,048 | 6 | 80.5 | 414× | 48/48 |
| Recheck | 8 | 63 | Last eight | 2,048 | 16 | 47 | 1,081× | 48/48 |
| Recheck | 32 | 1 | Last eight | 2,048 | 114.5 | 42 | 3,900× | 48/48 |

All 384 pairs agreed. The host showed large scheduling variations.
The short window favored caching in only 28 of 48 pairs. For a
single short prediction, direct iteration can avoid the cost of
preparation. The long-window ratios compare tens of thousands of
dependent reads per query with one cached index and coordinate lookup.
The cached timings exclude learning and preparation. Width and period
change together in these workloads, so their effects cannot be isolated
from the table.
