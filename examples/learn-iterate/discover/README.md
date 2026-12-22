# Discovering an integer feedback law from transitions

[`law::learn`](src/law.spec.mkt) takes exact scalar observations
`x → y`, a schedule switch and coefficient storage. The caller supplies
no proposed equations, degree, parameters or initial-state bank.
The learner builds a polynomial in the observed state coordinates.
The hypothesis here is deterministic, first-order, integer-polynomial
feedback. Other laws can agree on the training data and diverge later.

## Example

[`irregular`](src/law.mkt) uses six distinct inputs. These can come from
separate episodes. Sort them by input state, irrespective of time.

| Input | −4 | −1 | 0 | 1 | 3 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Next state | 14 | −1 | −2 | −1 | 7 | 47 |

```makoto
use law::Transition;

fn forecast() -> Option<i64> {
    let r = [
        Transition { x: -4, y: 14 },
        Transition { x: -1, y: -1 },
        Transition { x: 0, y: -2 },
        Transition { x: 1, y: -1 },
        Transition { x: 3, y: 7 },
        Transition { x: 7, y: 47 },
    ];
    let mut c = [0i64; 6];
    let m = law::learn(&r, true, &mut c);
    if m.status != 2 {
        return None;
    }
    law::rollout(&r, &c, m.width, 4, 3)
}
```

The active coefficients are `[14, −5, 1]`. They encode
`14 + (x+4)(−5 + (x+1)) = x² − 2`. Starting at the unseen state 4
gives `4 → 14 → 194 → 37634`. No input in that forecast occurs among
the training inputs. The same code learns `5 − x³` and `x⁶ − x³` in
the signed and sixth-degree examples.

## How it works

For each sorted pair `(xᵢ,yᵢ)`, evaluate the current approximation
`P(xᵢ)`. The next coefficient is

```text
aᵢ = (yᵢ − P(xᵢ)) / ∏_{j<i}(xᵢ − xⱼ)
```

Adding `aᵢ ∏_{j<i}(x − xⱼ)` leaves earlier observations unchanged.
Divide the residual by each positive gap exactly, avoiding a large
product. A zero residual appends a zero coefficient. Keep scanning
because a later observation can still raise the order. For N samples
and final width w, the reference (`fast=false`) evaluates all prior
coefficients, taking O(N²) work. The optimized path evaluates only
through the last active coefficient, taking O(Nw), including the
final replay. Both write N slots. Horner evaluation and feedback
rollout use iterative loops and constant extra space.

| Status | Interpretation |
| ---: | --- |
| 2 | Accepted. Width w gives degree w−1, with width 1 for constant laws including zero. At least one distinct point beyond w agrees. |
| 1 | Insufficient support. Too few observations or the interpolant needs the last point to fix a coefficient. |
| 0 | Rejected. Check ordering, storage, exact divisibility, numeric limits and consistency. |

Discard scratch on failure. To project, retain the active coefficients
and corresponding knots in order. To check restored coefficients
against the full observations, use [`certify`](src/law.mkt). Inputs and
intermediate feedback states must fit i32, coefficients, Horner
accumulators and the terminal result i64. Differences and products
use i128. A prediction outside those bounds returns `None`. A fit
can be rejected even if the final mathematical value fits, for example
when a partial polynomial exceeds the runtime bounds. There is no
rounding, noise model or missing-state reconstruction here. An
observation needs both the current and next state.

## Guarantees and ambiguity

The executable postconditions check every accepted candidate on
all observations, strict ordering, support and the leading coefficient.
A successful rollout agrees with mathematical iteration. The
[proofs](src/law.proof.mkt) separate the following results.

- `minimum` compares against every nonempty Newton representation
  with mathematical integer coefficients, the same ordered knots
  and width at most N. Cancelling positive gaps shows that every
  matching representation has the accepted prefix and only zeroes
  beyond it.
- `feedback` shows equality with every such fitting law at **every
  mathematical initial state and horizon**. This is conditional on
  the competing law fitting the samples and satisfying that bound.
- `ambiguity` constructs a higher-degree rival. Add
  `∏ᵢ(x − xᵢ)` to the learned polynomial. The result agrees at all N
  knots and differs at every other integer. Even an extra support
  point cannot establish an unrestricted teacher's identity.

These are soundness guarantees for accepted candidates. No theorem
claims that the search always finds a representable fit, or that
rejection proves impossibility.

## Native benchmark

The [driver](bench/src/main.mkt) rotates through eight input windows.
Each call learns, certifies, predicts at a held-out state outside the
window, checks the prediction and hashes the entire written coefficient
prefix and prediction. A wrong width, prediction or paired checksum
stops the program with a nonzero exit code. Only the timed driver
knows the generating equation.

Measured on macOS arm64, release build with a 512 KiB stack limit.
Each row reports median elapsed milliseconds per batch across three
runs of 12 alternating-order pairs. All 108 paired checksums matched.

| Rows | Degree | Fits per batch | Reference ms | Optimized ms | Horner stages per fit, reference / optimized |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2 | 262,144 | 119.5 | 86.5 | 21 / 21 |
| 64 | 6 | 16,384 | 408 | 154 | 2,471 / ≤875 |
| 256 | 2 | 4,096 | 1,436.5 | 80.5 | 33,411 / ≤1,533 |

The stage counts include prediction during fitting, certificate replay
and the held-out prediction. The first term drops from N(N−1)/2 to
at most the sum of min(i,w) for i from 1 through N−1. Both schedules
then spend w(N+1) stages. The host was contended. Even the four-row
case, with identical work, ranged from 17 to 438 ms across schedules.
Treat the timing ratios as specific to this run.

## Qualification

The library passed 373/373 native obligations and 20/20 examples,
with 201/206 executable lines covered. The driver including its
dependency passed 432/432 obligations and 25/25 examples, with 33/92
driver lines covered. The timed runs exercise the clock and reporting
paths separately. Checked native, ASan and TSan matched the
interpreter. The locked rebuild reproduced the binary and Ofuda.
Independent verification against the published sources regenerated
and replayed all 432 obligations with no search or cache. This was a
local unreviewed stage S0 rehearsal with a trusted native backend.

In disposable copies, mutations to the Horner sign, seed, strict order,
output check, support check, leading coefficient and three theorem
conclusions left proof obligations open. A separate mutation added
one to each synthesis quotient. Soundness proofs still passed because
the certificate rejected bad fits. Eleven example outcomes differed.
The commands below explicitly fail on a stated outcome mismatch
because `admits` checks what the contract allows. The README forecast
also ran in a separate consumer and returned `Some(37634)`.

From the repository root with the pinned Makoto 0.2 tools on PATH,
use a temporary package copy.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/discover
p="$out/discover"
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
bin="$b/target/release/discoverbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```
