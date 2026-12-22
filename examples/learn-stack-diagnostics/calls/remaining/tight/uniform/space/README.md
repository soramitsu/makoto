# What the inventory can tell us about peak and room

The [uniform theorem](../README.md) gives an exact **budget test**
for a common provider promise. The [separation proof](separation/src/separation.proof.mkt)
shows why that inventory alone cannot determine either the actual
peak or the available room. A second, standalone
[trace checker](src/space.spec.mkt) computes both quantities and
their worst paired shortfall on independently supplied finite data.
The [group checker](groups/README.md) reports these quantities
and their witnesses separately for every supplied provider group.

The pinned projection still has **1,635 open groups and 3,715 open
uses**. This package contains no measurements of their implementations.
It makes no claim of real stack exhaustion or real stack safety.

## Same inventory, opposite answers

Fix any certified inventory with at least one open group and a
previously established charge no greater than the largest retained
displacement K. Consider a common zero-credit requirement. The
[balanced-history lemma](../../../../strict/src/seal.proof.mkt)
provides a finite history rising by 16 bytes per step for n steps
and then unwinding. For arbitrary positive n with a representable
budget K + 16n, `separation::separate` proves the following statements
with exactly the **same** inventory throughout.

1. A flat history with zero peak fits K bytes at the projection origin.
2. A balanced history attaining 16n fails the common numerical test
   with that same room.
3. The same balanced history passes with K + 16n bytes of room.

The proof instantiates `uniform::exact` in all three cases. It
proves the upper bound at an arbitrary intermediate tick and gives
an attaining tick. These are abstract completions of missing
information. The proof does not assume that the real providers
can choose their behavior. In particular, a bound from disassembly,
an authorization statement or a deployment guarantee would add
information beyond this inventory.

The [native demonstration](bench/README.md) instantiates the
published aggregate with 1,635 **synthetic** limiting heads, zero
credit and both existing charges at 1,488 bytes. The flat and
64-byte histories end at zero. At 1,488 bytes of origin room their
paired shortfalls are 0 and 64 bytes. With 1,552 bytes of origin
room the 64-byte history fits exactly.

## Exact extrema on supplied cases

Each `Case` identifies an execution context in an independently
fixed list of IDs. Use the same ID order and one contiguous,
nonempty segment of the flat trace per row. `end` is the exclusive
end of that segment and `at` is the absolute sample index attaining
the claimed `peak`. Displacements are nonnegative additional bytes
from provider entry. Each segment must begin and end at zero.
Include downstream and reentrant work. The scanner verifies every
intermediate displacement against the claim and checks its actual
attainment. It rejects unused trailing data and missing rows.
Capacity and claimed peak reserve `usize::MAX` as invalid.

For every case compute room at the **provider entry** as
`capacity − reserved − occupied`. The last two quantities are
disjoint. The caller's retained bytes already belong to `occupied`.
Do not subtract them again. The projection-origin budget in the
separation theorem and the provider-entry room in the trace report
use different starting points.

```makoto
use space::Case;

fn two_cases() -> bool {
    let ids = [10usize, 11];
    let c = [
        Case { id: 10, capacity: 256, reserved: 32, occupied: 96, end: 3, at: 1, peak: 112 },
        Case { id: 11, capacity: 128, reserved: 16, occupied: 96, end: 6, at: 4, peak: 16 },
    ];
    let t = [0usize, 112, 0, 0, 16, 0];
    let r = space::inspect(&ids, &c, &t, 0);
    r.ok && r.peak == 112 && r.room == 16 && r.deficit == 0
}
```

A successful inspection means the reports are internally consistent.
`deficit` gives the largest **positive** excess of any recorded
displacement over its own entry room, or zero if all recorded cases
fit. `high`, `low` and `worst` name the attaining case indices for
peak, minimum room and shortfall respectively. In the example, the
112-byte peak and 16-byte minimum room occur in different cases.
Comparing them directly would report a spurious 96-byte excess.

The final argument is an erased arbitrary case index for the source
proof. The [sample and attained lemmas](src/space.proof.mkt) bound
each sample and identify witnesses for the extrema. The executable
uses a single pass over cases and samples with constant auxiliary
space. The recursive definitions are proof-only.

## Evidence boundary

The scanner checks the supplied IDs and bytes, arithmetic and trace
shape. Its caller must independently fix the ID list, authenticate
and bind the inputs to the intended build, justify room figures at
each entry, and establish completeness of cases and trace samples.
The scanner cannot detect an unrecorded excursion, a missing
execution omitted from both lists or a change in room within one
case. Real all-path safety needs a sound account of such possibilities,
including other contexts and asynchronous work. Finite measurements
alone do not yield that coverage. See the [evidence review](../../../contracts/partial/auth/evidence.md).

## Qualification

The interpreter, checked native build, ASan and TSan agreed on all
tests and examples with the native `makoto-linear/4` proof profile.
The counts include dependencies. The line coverage is the
interpreter's report for the selected package.

| Package | Proofs replayed | Examples and tests | Executable lines |
| --- | ---: | ---: | ---: |
| `stackspace` | 124/124 | 5/5 | 80/82 |
| `inventoryspace` | 3,275/3,275 | 118/118 | 13/14 |
| `spacebench` | 224/224 | 8/8 | 17/167 |

The benchmark's native release exercises heap preparation,
demonstration and timing loops outside the interpreter examples.
In separate disposable copies, removing the check for an attaining
tick left one of 14 goals open for `space::check`. Omitting the
reserved bytes from room left three of ten goals open for
`space::extend`. Selecting the smaller shortfall left two of
eleven open for the same item. Each change failed the proof check
with `K0201` on at least one obligation.

## Reproduce

From the repository root use the pinned Makoto 0.2 tools. The trace
checker and benchmark have no dependencies beyond each other.
The separate proof package uses the existing abstract inventory
model. Neither path requires a kernel image.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
u=remaining/tight/uniform
for part in . strict downstream closure remaining remaining/tight "$u" "$u/space" "$u/space/separation" "$u/space/bench"
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/Kamotsu.toml" "$src/$part/src" "$out/$part/"
done
s="$out/$u/space"
for pkg in "$s" "$s/separation" "$s/bench"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
```

Continue with the [native benchmark](bench/README.md#reproduce).
