# One stack budget for many provider groups

[`uniform::check`](src/uniform.spec.mkt) reduces the numerical
requirements for **one common provider guarantee** to two extrema.
It checks the original table against the [per-group proof](../README.md)
and finds both a representative with the least incoming credit and
one with the greatest retained displacement. These can be different
groups, and their limiting calls can be aliases of the representatives.

This is an alternative to calculating an individual numerical budget
for each of the 1,635 groups in the [pinned inventory](../../README.md).
It leaves the behavior of those providers unproved. Applying the
result to real code requires an independently established guarantee
covering every provider and caller state in the projection, including
nested work, callbacks, returns and reentry. The projection and
available stack must also be justified. [The evidence review](../../contracts/partial/auth/evidence.md)
records the remaining external premises.

## Decision

Call `check` with the same immutable inputs as `tight::check` and
one scratch index per port. If `tight::check` has already succeeded,
`scan` can reuse that validation on the same table and known bound.
The scan alone checks lengths and the sentinel on `known`. It cannot
authenticate the data or establish that the groups match the callers.
Never use a fabricated or stale `Envelope`.

```makoto
let e = uniform::check(&p, &keys, &pick, &a, &w, &out, known, &mut index);
let minimum = uniform::bound(e, need, peak);
let fits_room = uniform::fits(e, need, peak, room);
```

If `e.ok` is false, `bound` returns `usize::MAX` and `fits` returns
false. After a successful check, `groups` counts residual heads only.
When there are any, `low` and `high` index heads attaining `credit`
and `keep` respectively. For a common incoming requirement N, common
additional peak P and finite room R, all numerical checks hold exactly
when

- `known ≤ R`
- `N ≤ credit`
- `keep + P ≤ R`

When N fits, the minimum is `max(known, keep + P)`. The implementation
checks remaining space before adding. An unrepresentable sum, a sum
equal to the reserved sentinel, or excess need yields `usize::MAX`.
A room of `usize::MAX` always fails. With no residual groups only
`known` is charged, `keep` is zero, and `low`, `high` and `credit`
are `usize::MAX`. Any preexisting local maximum outside the table
must also fit the deployment's room at the same origin.

## Pinned projection

The verified run on the pinned file returned the following two
rows.

```text
uniform 1635 0 1488 1488
providers 1635 0 3715 0
```

The separate local peak was also 1,488 bytes. The exact common
numerical requirement is **zero incoming credit needed** and
**at least 1,488 + P bytes of room** at the projection origin,
where P is a proven bound on additional stack, including nested
work. Zero credit does not imply zero extra peak. With a hypothetical
64-byte peak this would require 1,552 bytes. The scan neither
establishes that hypothesis nor admits any provider.

See the [driver and reproduction steps](../../../README.md#a-common-stack-guarantee).

## Actual peak and available bytes

The [separation proof and trace checker](space/README.md) show
what extra evidence determines these quantities. The same inventory
admits different balanced histories and different amounts of room.
With independently supplied cases, `space::inspect` verifies the
largest peak, the least entry room and the worst excess of a peak
over its **own** case's room. Entry room already accounts for the
caller's retained bytes. Do not charge those bytes twice.

## Why both directions hold

The [scan](src/uniform.mkt) maintains a count, two attaining head
indices and inequalities covering every head in its processed prefix.
It scans each row once with constant extra storage. The combined
`check` costs linear time and uses the existing linear workspace of
`tight::check`. Each subsequent `bound` or `fits` query takes
constant time and storage.

The [`apply` lemma](src/uniform.proof.mkt) instantiates the common
bounds at an arbitrary head. The per-head equivalence gives the
charges at all of its uses, even when that provider's actual need
and peak are smaller than N and P. Conversely, a common charge that
fits every head must fit the heads attaining the two extrema.
`exact` proves equivalence to `all_fit` for all nonnegative N and P
and every finite nonnegative room. The universally quantified facts
and counting recursion are erased.

Exactness concerns applying the **same** numerical pair at every
group. A collection of different provider guarantees can still fit
when the uniform test fails. For example a large peak may only occur
in a group with little retained displacement.

## Example

In [`shared`](src/uniform.mkt), two heads each have an alias.
One alias sets the retained displacement to 128 bytes, while the
other sets the available credit to 4 bytes. A previously paid row
has a 32-byte total. For N = 4 and P = 32 bytes the common bound is
160 bytes. The proof and tests reject 159 bytes of room or a need of
5 bytes. They also check a stale group maximum, empty residual sets,
a dominating paid bound, length mismatch and arithmetic near
`usize::MAX`.

The [native benchmark](bench/README.md) compares repeated queries
on a precomputed envelope against rescanning a synthetic table
with 1,635 heads and 3,715 residual uses.

## Validation

All 3,254 native proof obligations replayed under `makoto-linear/4`.
All 117 tests and examples agreed in the interpreter, checked
native, ASan and TSan runs. Line coverage reached 97/98. The uncovered
line is the premature failure return in the shared-group example.

Four isolated mutations each left proof obligations open. Reversing
the credit or displacement comparison violated the scan invariant.
Ignoring the already paid bound violated the query contract. Changing
the overflow guard to reject equality alone left the addition unproved.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. The
portable tests require no image or external provider programs.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
for part in . strict downstream closure remaining remaining/tight remaining/tight/uniform
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/Kamotsu.toml" "$src/$part/src" "$out/$part/"
done
p="$out/remaining/tight/uniform"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" proof-coverage --report "$out/goals.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
```
