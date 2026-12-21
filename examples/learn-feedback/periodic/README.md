# Predict a periodic pair of signed states

Use this native Makoto library when the two updates are polynomials
but the **trajectory** repeats. A changing periodic trajectory cannot
be a single polynomial in the count. Unlike a full [finite table](../README.md),
this method only needs the states on the chosen trajectory. They may be
negative, sparse or far apart.

Consider `x′ = y` and `y′ = 1 − xy`. Start at `(0, 0)`. The observed
prefix is `(0, 0), (0, 1), (1, 1), (1, 0)`. The update after the last
pair returns to `(0, 1)`. The discovered orbit has size four and entry
one. Every three steps from that point return to the same pair.

```makoto
use system::State;
use law::Op;

fn example_pair() -> Option<State> {
    let states = [State {x:0,y:0}, State {x:0,y:1},
                  State {x:1,y:1}, State {x:1,y:0}];
    let one = Op {tag:0,coefficient:1};
    let minus = Op {tag:0,coefficient:-1};
    let x = Op {tag:1,coefficient:0};
    let y = Op {tag:2,coefficient:0};
    let left = [one,y];
    let right = [one,minus,x,y];
    periodic::certified(&states,&left,&right,1000000000)
}
```

This returns `Some(State {x:0,y:1})`. The second
[executable example](src/periodic.mkt) has `x′ = y`, `y′ = −xy²`
and cycles through `(1,−1), (−1,−1), (−1,1), (1,1)`. At `usize::MAX`
the answer on the measured host is `(1,1)`.

## What gets proved

[`discover`](src/periodic.mkt) takes the trace and two independently
supplied [integer polynomial laws](../../learn-nonlinear/README.md).
It checks every adjacent pair and computes the successor of the last
pair once. It searches the trace for that successor. The result
describes a valid repeat, which need not be the smallest period.
Failure returns an orbit of size zero. This includes an empty input,
a mismatched intermediate state, a missing closing edge, malformed
code, overflow or an explicit count operand. If the count enters
the rule, a repeated state alone cannot certify a cycle.

[`independent`](src/periodic.proof.mkt) proves count independence
by induction over each law's partial product and sum. The next
lemmas show that a checked transition can restart at any count and
that equal states stay equal for any number of further steps.
`periodic::exact` uses the quotient and remainder of the distance
from the cycle entry to prove **both** coordinates at every
nonnegative mathematical count.

`certified` combines the check with that theorem. On success its
[contract](src/periodic.spec.mkt) equates both outputs to the original
polynomial teacher. For repeated queries, call `discover` once,
then `forecast` on the unchanged trace and orbit. This costs one
index calculation per query and no allocation. A raw forecast
checks shape, so changing the trace or either law requires a fresh
certificate. The theorem concerns mathematical values. Constructing
the certificate uses checked `i128` evaluation.

## Reproduce

Stage the source packages from the repository root and use the
installed native Makoto tools.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
for part in newton newton/trace coupled nonlinear feedback feedback/periodic feedback/periodic/bench; do
    p="$out/learn-$part"
    mkdir -p "$p"
    cp -R "examples/learn-$part/src" "examples/learn-$part/Kamotsu.toml" "$p/"
done
lib="$out/learn-feedback/periodic"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize
b="$lib/bench"
exe="$b/target/release/periodicbench"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$exe.ofuda" "$exe"
shasum -a 256 "$exe" "$exe.ofuda" > "$out/hashes"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/hashes"
"$exe"
```

## Native results

The [benchmark](bench/src/main.mkt) checks counts 0–71, a billion
through a billion plus seven, `usize::MAX` and invalid or truncated
orbits against independent expectations. The timed baseline iterates
the laws for the first two ranges and rediscovers the orbit before
predicting for the billion-step range.

| Trace | Query range | Baseline calls | Baseline ns/query | Cached ns/query |
| --- | --- | ---: | ---: | ---: |
| Prefix then cycle | 0–7 | 131,072 | 91.55 | 4.05 |
| Prefix then cycle | 64–71 | 8,192 | 1,342.77 | 4.05 |
| Prefix then cycle | 10⁹–10⁹+7 | 131,072 | 137.33 | 5.72 |
| Signed cycle | 0–7 | 131,072 | 95.37 | 3.81 |
| Signed cycle | 64–71 | 8,192 | 1,159.67 | 4.53 |
| Signed cycle | 10⁹–10⁹+7 | 131,072 | 144.96 | 3.81 |

Each row gives medians of 16 alternating pairs. The cached path
repeats the same eight-query block over 2,097,152 calls per batch
to resolve short durations. All 96 normalized checksums matched and
reuse won all 96 pairs per query. Cached batches took 6–66 ms under
load, so the medians describe this run only.

The library replayed 2,377 obligations, including dependencies.
There are 19 local examples and 186 total tests and examples.
The two very large queries run as executable Boolean examples.
The all-count proof uses symbolic induction. Four scratch mutations
failed proof replay after changing the cycle entry, accepting count
operands, omitting the entry offset or ignoring the second channel.
The benchmark replayed 2,431 obligations with the independent
verifier. The locked rebuild reproduced both binary and Ofuda.
