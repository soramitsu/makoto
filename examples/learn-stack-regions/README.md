# Checking two descending stack regions

`regions` is a dependency-free Makoto library for the address arithmetic
of two stacks. Supply two entry stack pointers, their maximum downward
displacements and a minimum gap in bytes. After checking the layout
once, reuse it at every pair of execution prefixes within those budgets.

## Example

An entry pointer of 256 with a 160-byte budget reserves [96, 256).
A second entry pointer of 512 with a 224-byte budget reserves [288, 512).
The gap is exactly 32 bytes. At displacements of 80 and 112 bytes,
the current stack pointers are 176 and 400.

```makoto
fn current(x: usize, y: usize) -> Option<[usize; 2]> {
    if !regions::prepare(256, 160, 512, 224, 32) {
        return None;
    }
    regions::pointers(256, 160, 512, 224, 32, x, y)
}
```

For multiple queries on the same layout, keep the successful
`prepare` check outside the loop. `admits(160,224,x,y)` only checks
the two displacements. Use `checked(256,160,512,224,32,x,y)` to check
the whole layout again when inputs may have changed.

## Guarantee and assumptions

Let u and h be entry pointers, a and b the budgets and g the gap.
The [contract](src/regions.spec.mkt) requires that both subtractions
fit and that one of the following inequalities hold.

```text
u + g ≤ h − b       or       h + g ≤ u − a
```

The checker uses ordered subtractions so it never wraps a pointer
while adding the guard. Either address order is permitted. With
g = 0 the regions may touch at one excluded endpoint. A zero budget
is an empty interval whose entry pointer still serves as a boundary.
Equal tops require at least one zero budget and zero guard.

The [prefix lemma](src/regions.proof.mkt) proves that every pair of
displacements x in [0,a] and y in [0,b] yields in-range pointers and
the same minimum gap. The `disjoint` lemma chooses any occupied byte
from each active interval and proves their addresses differ with at
least g bytes strictly between them. The stack depths can vary
independently. No trace length is fixed.

**External evidence is required** for the two budgets and for the
actual entry stack pointers, allocation bounds and address mappings.
For example, [`ports::pair`](../learn-stack-walk/src/ports.spec.mkt)
checks two supplied control-flow certificates. Its
[`separated` lemma](../learn-stack-walk/src/ports.proof.mkt) bounds
the two SP displacements on the corresponding trace prefixes. Those
bounds can be passed to `regions::prefix` after `prepare` succeeds.

The arithmetic treats both stacks as half-open intervals in one
linear address space. A caller must establish that all relevant memory
accesses stay inside those intervals, including any ABI red zones,
saved state or extra frames. It must also rule out aliases if physical
separation matters. A numerical gap does not install or verify guard
pages. The example uses synthetic addresses and accesses no memory
through those values.

## Reproduce with Makoto 0.2

From the repository root, use a temporary directory to keep release
evidence, local policy and locks out of the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-stack-regions
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/regions.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/regions.info"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
bin="$b/target/release/regionbench"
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

Local proof replay accepted all 102 library obligations. All 32
examples agreed in the interpreter and native, AddressSanitizer and
ThreadSanitizer runs. Coverage reached all 16 executable lines.
Three individual mutations failed proof with `K0201`. They removed
the second stack's lower-bound check, omitted its budget from the gap
calculation, or omitted its live depth check.

## Native measurements

The [driver](bench/src/main.mkt) builds 256 layouts with varying
budgets and guards. In one workload the first stack is always lower.
In the other both orders occur. Each timed batch validates all layouts
once and performs 8,388,608 depth checks. The baseline also repeats
the entire layout check at each query. Reuse checks only the two
displacements. Both approaches prove the same acceptance condition
given the initial validation. The driver checks pointer results and
one-byte excesses before timing and compares weighted checksums of
accepted and rejected cases in each pair.

Three runs under a 512 KiB shell stack limit produced 48 alternating
pairs per workload. All 96 checksum comparisons agreed. Times are
median batch milliseconds. Ratios are medians of the per-pair
`checked_ms / reuse_ms` values.

| Workload | Checked ms | Reuse ms | Paired ratio | Reuse wins |
| --- | ---: | ---: | ---: | ---: |
| Ordered | 41.5 | 26 | 1.65× | 30/48 |
| Mixed | 141 | 17 | 4.24× | 39/48 |

The host showed large scheduling variations. These measurements
cover numeric validation and query processing. They exclude the cost
of establishing the input budgets and addresses.

Independent verification replayed 209 of 209 benchmark obligations
without search or cache. The locked rebuild reproduced the executable
and Ofuda byte for byte. This unreviewed local macOS ARM64 build
used the trusted stage S0 backend. The SHA-256 file digests were

```text
33064dac336dc69b688648c0e7c2e16574d3c9a8770776c537a41efb6260c7dd  regionbench
9d14785caf41e81a360754e70147f7c6bb453c1d3fc13f49cdd9503e47a6cb1a  regionbench.ofuda
```
