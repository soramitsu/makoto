# Learning a shared update with hidden initial states

Each episode uses the same nonlinear update and starts from its own unknown
state. Supply candidate programs, a finite list of complete initial vectors
per episode, and readings of any channels at any ticks. The learner finds
the fewest violated intervals across all episodes. It reports ambiguity
separately for the program and for each initial state.

## Example

The two candidate updates are `(x*y, x-y)` and `(x*y, x+y)`. The initial
`y` is hidden in both episodes. All reliable observations are of `x`.
One `y` observation is corrupt. With a budget of one miss the second
program wins. The initial states are `(2,3)` and `(-2,3)`. The first
episode's held-out `x` at tick 3 is 330. A zero budget rejects both
programs.

This Makoto function body returns true for the recovered solution.
Use the dependencies in [bench/Kamotsu.toml](bench/Kamotsu.toml).

```makoto
let code = [
    dag::Op { tag: 0, a: 0, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 0, a: 1, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 4, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 2, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 3, a: 0, b: 1, c: 0, literal: 0 },
];
let pool = [2usize, 4, 2, 3];
let starts = [0usize, 2];
let seeds = [2i128, 3, 2, 4, -2, 5, -2, 3];
let choices = [2usize, 0, 4, 6];
let log = [
    infer::Reading { tick: 1, channel: 0, lo: 6, hi: 7 },
    infer::Reading { tick: 2, channel: 0, lo: 29, hi: 30 },
    infer::Reading { tick: 2, channel: 0, lo: -7, hi: -5 },
    infer::Reading { tick: 1, channel: 0, lo: -6, hi: -6 },
    infer::Reading { tick: 2, channel: 1, lo: 700, hi: 800 },
];
let episodes = [
    infer::Episode { begin: 0, end: 2, first: 0, stop: 2 },
    infer::Episode { begin: 2, end: 5, first: 2, stop: 4 },
];
let mut roots = [0usize; 2];
let mut picks = [infer::blank(); 2];
let mut seed = [0i128; 2];
let mut state = [0i128; 2];
let mut work = [0i128; 5];
let fit = infer::learn(
    &code, &pool, &starts, &seeds, &choices, &log, &episodes, 1,
    &mut roots, &mut picks, &mut seed, &mut state, &mut work,
);
if fit.status != 2 || fit.first != 1 || fit.misses != 1
    || picks[0].tied || picks[1].tied || picks[0].first != 1 || picks[1].first != 3 {
    return false;
}
let q = infer::forecast(
    &code, &pool, &starts, &seeds, &choices, &log, &episodes, 1, 0, 3, 0,
    &mut roots, &mut picks, &mut seed, &mut state, &mut work,
);
q.known && q.program == 1 && q.choice == 1 && q.value == 330
```

The [executable examples](src/infer.mkt) also query the second episode at
tick zero, recover its hidden initial value, and exercise ties, episodes without
observations, invalid inputs and overflow.

## Inputs and outcomes

* The width `W` is the length of each of the `roots`, `seed` and `state`
  buffers. It must be positive. Give `work` at least `code.len()` cells
  and `picks` exactly one entry per episode.
* Program `k` uses the `W` roots at offset `starts[k]` into `pool`.
  All channels read the previous state. See [iteration](../README.md)
  for the DAG instruction set and checked evaluation rules.
* Each episode uses the half-open reading range `begin..end` in `log`
  and a nonempty seed range `first..stop` in `choices`. Choice `j` selects
  the `W` consecutive cells at offset `choices[j]` into `seeds`. Episodes
  may share candidate lists. They choose their entries independently.
* Omit missing measurements. An empty log range gives every seed in that
  episode cost zero. Each included reading counts once, including repeats
  and overlapping ranges. Each violation of the closed interval `[lo,hi]`
  costs one regardless of magnitude. The budget is global.
* State and program identities are indices. Duplicate entries remain
  distinct alternatives, even when they encode identical values.

| `Fit.status` | Meaning |
| ---: | --- |
| 0 | Invalid input or inconclusive computation |
| 1 | Every program exceeds the budget even with its best initial states |
| 2 | A unique program minimizes total loss within budget |
| 3 | At least two programs tie for the best loss within budget |

For 2 or 3, `Fit.first` is the winning program index, `roots` is its root
vector, and `Fit.misses` is the attained global minimum. For 3,
`Fit.other` identifies a second winning program. For either outcome
`picks[i]` describes the optimal initial states under the first winner.
Its `first` is a choice index, `misses` is the episode minimum, and
`tied` indicates a second witness in `other`. Ignore scratch on failure.

`forecast` refits and takes an episode, tick and channel after the budget.
A known value requires a unique minimum program and a unique optimal seed
for the requested episode. Ambiguity in unrelated episodes is harmless.
On any failure or relevant tie it returns `known == false`, even if some
tied alternatives predict the same value. Hold out test cells by omitting
them from the log. These predictions describe the best supplied model.
Other models inside the budget may disagree, and the true dynamics or
initial states might be missing from the supplied alternatives.

Malformed ranges, bad roots, empty banks, invalid buffers, reversed
intervals, invalid channels and checked arithmetic failures give status 0.
The search evaluates even losing candidates. An overflow in any attempted
trajectory makes the result inconclusive. Unreferenced readings or state
vectors are ignored. Runtime arithmetic uses checked `i128` and `usize`.

## Why the search works

For a fixed program `p`, write `c(p,i,j)` for the interval violations in
episode `i` with choice `j`. The only shared decision is the program, so
its optimal cost is `sum_i min_j c(p,i,j)`. The [proofs](src/infer.proof.mkt)
establish this over arbitrary legal joint assignments by induction.
`infer::separable` shows that the sum lower-bounds the cost of any such
assignment. The chosen witnesses attain that sum. `infer::joint` combines
this with the minimum across programs. The [contracts](src/infer.spec.mkt)
also certify the tie witnesses, strict inequalities for unique winners,
and equality of every known forecast with `dag::state_at`.

With `P` programs and `K_i` choices in each of `E` episodes, the exhaustive
search scores `P × E × product_i K_i` episode trajectories. The factored
search scores at most `(P+1) × sum_i K_i`, including a final pass over
the winning program to reconstruct the choices. The required scratch
space is linear in `W + code.len() + E`. Each trajectory advances from its
current state on later ticks, reuses the state on equal ticks, and restarts
from its candidate seed on a rewind. The decomposition requires independent
initial-state choices. Cross-episode constraints such as using each seed
only once would require a different search.

## Native comparison

The [driver](bench/src/main.mkt) alternates which implementation runs
first across 16 pairs per workload. Each episode chooses between
`(2,3)` and `(-2,3)` and supplies two noisy readings of `x`. The last
episode also has a corrupted measurement of `y`. The program bank has the
two updates from the example. The order of programs changes within each
batch, and both signs are exercised for the first episode. Before timing,
the driver checks both solutions against the expected seeds, program and
loss, rejects a zero budget and tests the held-out value 330 or 30.

The baseline enumerates every joint assignment for this binary-choice
fixture and restarts at the seed for each observation. The measured
improvement combines factorization with forward continuation. The
production library accepts arbitrary finite choice lists. Only the
benchmark caps the number of episodes at six. The driver hashes the
selected program offset, total loss and every seed choice in both paths,
and rejects a mismatch.

Median milliseconds per batch in the independently verified locked
release on a shared arm64 host follow.

| Episodes | Calls | Exhaustive ms | Factored ms | Factored wins | Ties |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 32,768 | 13 | 12.5 | 10 | 2 |
| 4 | 8,192 | 172.5 | 18 | 16 | 0 |
| 6 | 6,144 | 651.5 | 16 | 16 | 0 |

The reported run used about 8.6 seconds of CPU over 16 seconds elapsed.
Host load varied substantially. The single-episode control shows no
dependable gain. All three runs matched all 48 paired checksums, and the
factored path won every four- and six-episode pair in each run.

## Reproduction

Run from the repository root with Makoto 0.2 tools on the path.
A disposable copy keeps artifacts and generated locks outside the examples.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
src=examples/learn-iterate
out="$(mktemp -d)"
p="$out/latent"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$out/"
cp -R "$src/latent/Kamotsu.toml" "$src/latent/src" "$p/"
cp -R "$src/latent/bench/Kamotsu.toml" "$src/latent/bench/src" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/latentbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/results.txt"
cat "$out/results.txt"
```

The library and dependency replayed all 1,327 obligations. All 30 tests
and examples passed in the interpreter and agreed in checked native,
ASan and TSan runs. The driver adds two portable examples for 32 total.
Line coverage was 256 of 274 in `infer` and 108 of 177 in the driver.
The release runs separately exercise timing and reporting. The example
function body above was also checked and run in a disposable package.

Eight isolated mutations failed proof replay with K0201. They excluded
the lower endpoint, reused a stale state on advancing ticks, lost a seed
tie, omitted an episode's loss, reported a program tie as unique, allowed
a forecast from tied programs, ignored seed ambiguity and replaced a
prediction with zero.

The locked build reproduced the executable and Ofuda byte for byte.
Independent verification accepted all 1,458 release goals at S0 with
the trusted native backend and an unreviewed specification. Kamotsu
reported Ofuda identity
`7bb44fd80a05f2395937056ce7acca21820e13a0a45e4e6fcc457d493308ebd9`
and artifact identity
`745c311669235a12688a28205b315725e3711f60d7241a87d83bc7719076e1fb`.
