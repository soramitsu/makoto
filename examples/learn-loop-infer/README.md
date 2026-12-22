# Discover loop invariants in native Makoto

`carrycli` reads one Makoto source file and writes an annotated copy to
standard output. The [analyzer](src/discover.mkt) and the [file
driver](cli/src/main.mkt) are ordinary Makoto programs. Run `kamotsu check`
on the resulting package to verify the candidate. Source discovery is
separate from the trusted proof checker.

## Try it

Use the Makoto 0.2 tools on your path from the repository root. The
following works in a scratch directory, retains the original sources
and compares newly generated annotations with the checked-in results.

```sh
set -e
out="$(mktemp -d)"
for part in learn-invariants learn-quadratic learn-higher learn-newton learn-loop-infer learn-loop-infer/cli \
            learn-loop-infer/bench learn-loop-infer/polynomial learn-loop-infer/polynomial/bench \
            learn-loop-infer/higher learn-loop-infer/higher/bench \
            learn-loop-infer/series learn-loop-infer/series/bench \
            learn-loop-infer/mixed learn-loop-infer/mixed/bench \
            learn-loop-infer/coupled learn-loop-infer/coupled/bench \
            learn-loop-infer/mutual learn-loop-infer/mutual/bench \
            learn-loop-infer/fixtures learn-loop-infer/fixtures/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/Kamotsu.toml" "examples/$part/src" "$out/$part/"
done
lib="$out/learn-loop-infer"
examples="$lib/fixtures"
poly="$lib/polynomial"
high="$lib/higher"
series="$lib/series"
mixed="$lib/mixed"
paired="$lib/coupled"
mutual="$lib/mutual"
cp -R examples/learn-loop-infer/mutual/inputs "$mutual/"
cp -R examples/learn-loop-infer/coupled/inputs "$paired/"
cp -R examples/learn-loop-infer/mixed/inputs "$mixed/"
cp -R examples/learn-loop-infer/series/inputs "$series/"
cp -R examples/learn-loop-infer/higher/inputs "$high/"
cp -R examples/learn-loop-infer/polynomial/inputs "$poly/"
cp -R examples/learn-loop-infer/fixtures/inputs "$examples/"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/discovery.json"
kamotsu --package "$lib" test --native --sanitize
kamotsu --package "$lib/cli" build --release --native-proofs --unreviewed
tool="$lib/cli/target/release/carrycli"
for item in feedback offset window sums; do
    "$tool" "$examples/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$examples/src/$item.mkt"
    cp "$out/$item.mkt" "$examples/src/$item.mkt"
done
kamotsu --package "$examples" check
kamotsu --package "$examples" proof-coverage --report "$out/coverage.json"
kamotsu --package "$examples" test --native
for item in growth decay; do
    "$tool" "$poly/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$poly/src/$item.mkt"
    cp "$out/$item.mkt" "$poly/src/$item.mkt"
done
kamotsu --package "$poly" check
kamotsu --package "$poly" proof-coverage --report "$out/quadratic.json"
kamotsu --package "$poly" test --native
for item in cubic quartic; do
    "$tool" "$high/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$high/src/$item.mkt"
    cp "$out/$item.mkt" "$high/src/$item.mkt"
done
kamotsu --package "$high" check
kamotsu --package "$high" proof-coverage --report "$out/higher.json"
kamotsu --package "$high" test --native
for item in project seventh; do
    "$tool" "$series/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$series/src/$item.mkt"
    cp "$out/$item.mkt" "$series/src/$item.mkt"
done
kamotsu --package "$series" check
kamotsu --package "$series" proof-coverage --report "$out/series.json"
kamotsu --package "$series" test --native
for item in cross squares; do
    "$tool" "$mixed/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$mixed/src/$item.mkt"
    cp "$out/$item.mkt" "$mixed/src/$item.mkt"
done
kamotsu --package "$mixed" check
kamotsu --package "$mixed" proof-coverage --report "$out/mixed.json"
kamotsu --package "$mixed" test --native
for item in before after; do
    "$tool" "$paired/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$paired/src/$item.mkt"
    cp "$out/$item.mkt" "$paired/src/$item.mkt"
done
kamotsu --package "$paired" check
kamotsu --package "$paired" proof-coverage --report "$out/coupled.json"
kamotsu --package "$paired" test --native --sanitize
for item in lift fall; do
    "$tool" "$mutual/inputs/$item.mkt.in" > "$out/$item.mkt"
    cmp "$out/$item.mkt" "$mutual/src/$item.mkt"
    cp "$out/$item.mkt" "$mutual/src/$item.mkt"
done
kamotsu --package "$mutual" check
kamotsu --package "$mutual" proof-coverage --report "$out/mutual.json"
kamotsu --package "$mutual" test --native --sanitize
```

To try another function, start with an input below. Keep the specification
in its own `.spec.mkt` file. Write output to a new file and check the exit
status before replacing a source file. A successful candidate still needs
proof replay against your specification.

| Input | What discovery adds | Annotated result |
| --- | --- | --- |
| [Mutual feedback](mutual/inputs/lift.mkt.in) | Recovers `x = i²` and `y = i² + i` from two simultaneous nonlinear updates. | [rise](mutual/src/lift.mkt) |
| [Signed feedback](mutual/inputs/fall.mkt.in) | Proves two decreasing integer-valued quadratics with nonzero starting values. | [descend](mutual/src/fall.mkt) |
| [Read before update](coupled/inputs/before.mkt.in) | The temporary retains the old position even when the position changes before the store. | [original](coupled/src/before.mkt) |
| [Read after update](coupled/inputs/after.mkt.in) | Substitutes the new position into the increment and derives a different cubic. | [shifted](coupled/src/after.mkt) |
| [Cross products](mixed/inputs/cross.mkt.in) | Collects `y*i*x` and `x*y*i` into the same term and sums it over the loop | [gain](mixed/src/cross.mkt) |
| [Squared inputs](mixed/inputs/squares.mkt.in) | Proves a signed curvature that depends on both inputs | [spread](mixed/src/squares.mkt) |
| [Runtime difference table](series/inputs/project.mkt.in) | Outer polynomial state and updated and pending portions of the inner loop | [shift](series/src/project.mkt) |
| [Seventh-degree forecast](series/inputs/seventh.mkt.in) | Relation to the signed coefficients and a proof of the returned entry | [forecast](series/src/seventh.mkt) |
| [Quadratic increment](higher/inputs/cubic.mkt.in) | Cubic carry with signed repeated powers | [growth](higher/src/cubic.mkt) |
| [Cubic increment](higher/inputs/quartic.mkt.in) | Quartic carry with a negative leading coefficient | [balance](higher/src/quartic.mkt) |
| [Increasing increments](polynomial/inputs/growth.mkt.in) | Quadratic in `tick` with a `tick * scale` term | [forecast](polynomial/src/growth.mkt) |
| [Decreasing increments](polynomial/inputs/decay.mkt.in) | Negative curvature and repeated parameter terms | [residual](polynomial/src/decay.mkt) |
| [Feedback](fixtures/inputs/feedback.mkt.in) | `value == 3*tick + 5*scale + 7` | [forecast](fixtures/src/feedback.mkt) |
| [Descending counter](fixtures/inputs/offset.mkt.in) | `acc == -11*pos - 2*reading - 9` | [descend](fixtures/src/offset.mkt) |
| [Previous cell](fixtures/inputs/window.mkt.in) | `prior == pixels[col - 1] + 7` and completed output prefix | [window](fixtures/src/window.mkt) |
| [Clipped sum](fixtures/inputs/sums.mkt.in) | Carry bound, recursive prefix relation and the fact needed at the write | [sums](fixtures/src/sums.mkt) |

## What is inferred

**Nonlinear feedback in both directions.** Both next values are
quadratic expressions in the old pair. The first two transitions
propose two quadratic trajectories. The analyzer checks all coefficients
of both recurrence identities before printing anything. The checker
then replays the proof against the actual source. The [mutual feedback
examples](mutual/README.md) include a change that preserves the first
four transitions yet invalidates the rule on the fifth.

**Coupled loop states.** When `x` advances by a fixed amount and `y`
accumulates a polynomial in `x` and the index, the analyzer locates
the read of `x`. It substitutes the correct affine expression and sums
the remaining quadratic in the index. The result combines an affine
invariant for `x` with a cubic invariant for `y`. Both states are
returned. The [coupled examples](coupled/README.md) prove both outputs
against two direct evaluators for every `u16` count.

**Two independent inputs and a counter.** For a loop with seed `A(x,y)`
and increment `B(x,y) + i*C(x,y)`, collect signed terms in each of
`A`, `B` and `C`. The six monomials are `1, x, y, x², xy, y²`.
The invariant after `i` steps is

```text
2*carry == C(x,y)*i*(i-1) + 2*(B(x,y)*i + A(x,y))
```

This is symbolic discovery from source. The [multivariate examples](mixed/README.md)
use a shared proof of one step and verify two constant-time evaluations
at every combination of the three `u16` arguments.

**Arbitrary degree in the Newton basis.** Each coefficient is the
initial value of a forward difference. For a table supplied by the
caller, the analyzer checks the two nested loops and recovers the
relation between the updated prefix and the unmodified suffix. For a
literal table it recognizes a loop over `basis::advance` and uses the
original coefficient array in the invariant. `discover::degree` returns
the highest nonzero literal index, ignoring trailing zeros. It returns
`None` for runtime tables, all-zero literals and unsupported input.
The [series examples](series/README.md) show how to fit a table
from observations and prove the result against the teacher at any
requested count. Every successful update uses checked `i128` arithmetic.

**Cubic and quartic invariants.** For a single `u16` count and
`i128` carry, the analyzer combines repeated powers of the counter
and simulates the first four updates. [The fitter](../learn-higher/README.md)
uses the five states to recover a polynomial. It checks the initial
state, the first difference and the trace. The emitted invariant
multiplies the state by 12 for exact integer arithmetic and uses
`power::advance` to prove preservation. The [direct forms](higher/src/direct.mkt)
are checked against both original loops at every count.

**Quadratic invariants.** For a scalar loop on two `u16` arguments,
collect terms in the initialization and the update. The incoming carry
must have coefficient one. Run two steps at input zero and one step
at input one. The [quadratic fitter](../learn-quadratic/README.md)
solves for the first difference and the starting line, replays the
observations and checks the inferred coefficients against the loop.
For example, starting at `5*scale + 7` and adding `3*tick - 2*scale + 5`
per step yields

```text
2*value == 3*tick*(tick-1) + 2*(-2*tick*scale + 5*tick + 5*scale + 7)
```

The factor of two keeps the invariant exact for odd increments.
The emitted magnitude bound uses the maximum absolute initial value
and step change for signed `i16` coefficients and unsigned `u16` input
and counter. It lets the checker prove safety of the original `i64`
arithmetic. The [direct implementations](polynomial/src/direct.mkt)
reuse the coefficients in a constant number of operations.
`direct::equivalent` proves both optimizations for all input pairs.

**Affine feedback.** The analyzer reads a function of two `u32` arguments
and one `i64` carry. It collects terms in the initialization and successor,
including repeated terms, signed constants and constant multipliers.
It probes the first transition with the immutable input set to 0 and 1.
[The fitter](../learn-invariants/README.md) interpolates a relation, then
checks initialization and symbolic preservation for every input and index.
For example, the following update has the linear solution shown above.

```text
value = value*2 - tick*3 - scale*5 - 4
```

Changing the coefficient of `tick` to 4 leaves both probes unchanged.
The preservation check rejects that change. This test distinguishes
induction from matching a few observed transitions.

**Previous cell.** The analyzer follows the captured input, index, local
cell, destination and previous value across the store and carry update.
It shifts the input reference back by one at the loop head. Adding the
current and preceding cell offsets gives the completed output relation.

**Clipped prefix.** The analyzer captures the incoming accumulator,
temporary sum, comparison bound and stored value. It relates that
carry to the caller's [`prefix` specification](fixtures/src/sums.spec.mkt).
The multiplier is part of the executable update. It must agree with the
independently supplied specification. Changing it from 3 to 2 leaves
an open assertion even when the analyzer proposes a candidate.

## Supported input

The frontend recognizes a deliberately small grammar. The examples
show the required declarations and order of assignments. Identifiers,
decimal constants, whitespace and line comments can vary. Use a single
unannotated loop with a unit counter increment or the exact nested
finite-difference scan shown in [project.mkt.in](series/inputs/project.mkt.in).
Both Newton forms use `usize` counters and require the
[newton dependency](series/Kamotsu.toml). The literal form starts with
a signed decimal carrying the `i128` suffix. The remaining signed decimals
may omit it. Table length determines the available orders.

For multivariate inputs, write a public function of three `u16` arguments
returning an `i128` carry. The last argument is the count. Start with
the [cross-product input](mixed/inputs/cross.mkt.in), including the
separate increment local. Use at most two parameter factors and one index
factor per term, each cast to `i128`. The seed cannot use the index.
Include [the mixed module](mixed/src/mixed.proof.mkt) for proof replay.

For coupled states, start with two signed `i128` locals and a `u16`
counter. The first state changes by one nonzero signed constant. The
second adds a temporary computed from the first state and the counter.
Use a signed sum of terms in `1, x, i, x*x, x*i, i*i` and return
`[x, y]`. The [coupled grammar](coupled/README.md#supported-source)
shows the supported update orders.

For nonlinear mutual feedback, compute both new values in separate
locals before assigning either one. Use signed sums of `1, x, y, x*x,
x*y, y*y` in the two expressions. Both trajectories must pass the
[quadratic identity checks](mutual/README.md#supported-source).
Sequential reads of an updated value are outside this family.

The two byte-slice families use `u16` storage, the binder `k` in
generated quantifiers, and the exact recurrence shapes shown above.
Use a fresh `k` and name the clipped recurrence specification `prefix`.
For affine or quadratic carries, write a public function with the
immutable input first and the count second. Use a signed sum of
constant multiples of the carry, index and input, with optional
constants. For cubic and quartic carries use the following form.
The package containing the generated file must depend on `higher`,
as shown in the [manifest](higher/Kamotsu.toml).

```makoto
pub fn cubes(n: u16) -> i128 {
    let mut y: i128 = 0;
    let mut i: u16 = 0;
    while i < n {
        let change = (i as i128) * (i as i128) * 3 + (i as i128) * 3 + 1;
        y = y + change;
        i = i + 1;
    }
    y
}
```

The seed is a signed `i16` literal. Use a separate local for the
increment, which must be quadratic or cubic in the index after
collecting like powers. Repeat the cast for every factor. In the
fixed-degree families, start the counter at zero, place decimal multipliers
after their variables and keep partial coefficient sums within `i16`.
Changing counter strides and unrelated loops are outside this grammar.
Only the mutual feedback family supports nonlinear products involving
both prior states in both updates. For degree
above four use a Newton table. The parser for explicit powers stops at
cubic increments.

The CLI accepts files of at most 16 KiB. Status 1 means no candidate,
2 means a missing or oversized path, 3 means open failed and 4 means a
failed or oversized read. It never opens the original for writing.
The recognizer is a proposal mechanism. It does not type-check the
input or prove that a detected binding has its intended meaning.
Makoto checks every inserted fact in the original executable context.

## Native measurements

Continue with the scratch package above. These are unreviewed, local
builds. The first driver measures source classification including
coefficient fitting for the fixed-degree scalar families, normalization
of mixed products, substitution of coupled states, the two nonlinear
feedback identities and recognition of the two Newton loop forms.
It excludes disk access,
rendering, compiler startup and proof search. The execution drivers compare
certified loops with [optimized scans](fixtures/src/faster.mkt) and
[direct polynomials](polynomial/src/direct.mkt).

```sh
printf '%s\n' '[capabilities]' 'allow = ["io", "env", "fs"]' > "$out/tool.toml"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timing.toml"
kamotsu --package "$lib/cli" verify --policy "$out/tool.toml" --unreviewed "$tool.ofuda" "$tool"
kamotsu --package "$lib/cli" build --release --locked --native-proofs --unreviewed
for part in "$lib/bench" "$examples/bench" "$poly/bench" "$high/bench" "$series/bench" "$mixed/bench" "$paired/bench" "$mutual/bench"; do
    case "$part" in
        "$lib/bench") name=carrybench ;;
        "$examples/bench") name=annotbench ;;
        "$poly/bench") name=polybench ;;
        "$high/bench") name=higherbench ;;
        "$series/bench") name=seriesbench ;;
        "$mixed/bench") name=mixedbench ;;
        "$paired/bench") name=coupledbench ;;
        "$mutual/bench") name=mutualbench ;;
    esac
    bin="$part/target/release/$name"
    kamotsu --package "$part" build --release --native-proofs --unreviewed
    kamotsu --package "$part" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
    kamotsu --package "$part" build --release --locked --native-proofs --unreviewed
done
"$lib/bench/target/release/carrybench" > "$out/analysis.csv"
"$examples/bench/target/release/annotbench" > "$out/loops.txt"
"$poly/bench/target/release/polybench" > "$out/curves.txt"
"$high/bench/target/release/higherbench" > "$out/higher.txt"
"$series/bench/target/release/seriesbench" > "$out/series.txt"
"$mixed/bench/target/release/mixedbench" > "$out/mixed.txt"
"$paired/bench/target/release/coupledbench" > "$out/coupled.txt"
"$mutual/bench/target/release/mutualbench" > "$out/mutual.txt"
cat "$out/analysis.csv" "$out/loops.txt" "$out/curves.txt" "$out/higher.txt" "$out/series.txt" "$out/mixed.txt"
cat "$out/coupled.txt" "$out/mutual.txt"
```

In [the analysis driver](bench/src/main.mkt) family 0 is rejection,
1 is a clipped prefix, 2 is an adjacent-cell carry, 3 is affine,
4 is quadratic, 5 is cubic and 6 is quartic. Local macOS Arm64
release runs measured the other families as follows. Each median covers
16 batches of 16,384 classifications, alternating two source inputs.

| Family | Source | Median per classification |
| ---: | --- | ---: |
| 7 | Runtime difference table | 1.68 µs |
| 8 | Literal difference table | 4.00 µs |
| 9 | Multivariate scalar loop | 4.61 µs |
| 10 | Coupled states, read before update | 4.76 µs |
| 11 | Coupled states, read after update | 4.88 µs |
| 12 | Simultaneous nonlinear feedback | 12.57 µs |

These numbers include parsing. Family 12 was measured in a separate
run under high load. The [series](series/README.md),
[multivariate](mixed/README.md), [coupled](coupled/README.md)
and [mutual feedback](mutual/README.md)
benchmarks measure execution separately.

[The execution driver](fixtures/bench/src/main.mkt) checks all 65,536
byte pairs and runs 16 alternating pairs per workload. The ratio
`generated_ms / optimized_ms` exceeds one when the optimized code wins.
For the scalar cases the reported length is the maximum of four
consecutive counts. The direct functions use the inferred formulas.
The [relations](fixtures/src/faster.spec.mkt) prove scalar results and
the entire final contents of both output buffers.

[The polynomial driver](polynomial/bench/src/main.mkt) compares the
two generated loops with their direct forms at counts near 32 and
256. It checks both forms against expanded expressions on 72 input
pairs, then varies both the parameter and count inside the timed runs.

[The higher-degree driver](higher/bench/src/main.mkt) compares generated
loops and direct evaluation for counts 25–32 and 249–256. The
[optional short-count cache](../learn-higher/README.md#repeated-short-predictions)
is timed separately, including its construction cost.

## Choosing an implementation

Fit once and reuse a rule across predictions. For short scans of at
most 32 bytes, `faster::saturated` keeps an unclipped sum and clips
only the output stores. The maximum sum is `32 * 255 * 3 = 24480`.
A fixed first block of 16 makes unrolling possible. For longer scans
the function stops reading after saturation and fills the remaining
output. The execution driver checks both sides of the dispatch,
including lengths 0 through 65. Time representative inputs before
choosing a default.
