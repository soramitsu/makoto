# Exact numerical requirements for shared terms

For a single numerical guarantee that must work for every group,
the [uniform checker](uniform/README.md) reduces the checked table
to two extrema and the previously established stack charge.

[`tight::check`](src/tight.spec.mkt) verifies that both extrema of
each unresolved term are attained by real rows of the abstract
input. The two rows can differ. For each representative h, let
`U(h)` contain the residual rows assigned to h. A successful check
certifies the following equations.

- `out[h].credit = min(depth[i] for i in U(h))`
- `out[h].keep = max(live[owner[i]] + depth[i] for i in U(h))`

Together these make the numerical head condition necessary and
sufficient. Fix a proposed need, a nonnegative peak and an available
room. The head inequalities

    need <= out[h].credit
    out[h].keep + peak <= room

hold exactly when every i in `U(h)` satisfies

    need <= depth[i]
    live[owner[i]] + depth[i] + peak <= room

These are conditions on abstract numbers. A successful check provides
no evidence that a provider actually satisfies a proposed need and
peak. The theorem is per existing representative. The checker does
not regroup terms or establish that two different representatives
are interchangeable.

## Example with different witnesses

The three unresolved uses share key 4. The smallest depth is 4 at
row 1. The largest retained amount is 72 at row 2. Row 3 has a
resolved label, so its charge of 37 contributes to the independent
known bound.

| Row | Live | Depth | Live + depth | Role |
| ---: | ---: | ---: | ---: | --- |
| 0 | 16 | 24 | 40 | Representative |
| 1 | 16 | 4 | 20 | Credit witness |
| 2 | 64 | 8 | 72 | Keep witness |
| 3 | 16 | 4 | 20 | Resolved, label peak 17 |

A need of 4 and peak of 8 fit in room 80. Raising the need to 5 or
reducing the room to 79 fails. This example proves all three cases
and checks the two witness indices.

```makoto
use frontier::Port;
use frontier::Entry;
use saturate::Label;
use terms::Term;

fn example_pair(fast: bool) -> bool {
    let p = [
        Port { owner: 0, slot: 0, depth: 24, kind: 3 },
        Port { owner: 0, slot: 1, depth: 4, kind: 3 },
        Port { owner: 1, slot: 2, depth: 8, kind: 3 },
        Port { owner: 0, slot: 3, depth: 4, kind: 3 },
    ];
    let keys = [4usize; 4];
    let pick = [usize::MAX, usize::MAX, usize::MAX, 0usize];
    let a = [Entry { live: 16, via: 0 }, Entry { live: 64, via: 1 }];
    let w = [Label { rank: usize::MAX, peak: 17, hop: usize::MAX, port: usize::MAX }];
    let mut out = [Term { head: 0, keep: 0, credit: 0 }; 4];
    let mut idx = [0usize; 4];
    let known = terms::solve(&p, &keys, &pick, &a, &w, &mut out, &mut idx, true);
    if known != 37 || out[0].head != 0 || out[0].credit != 4 || out[0].keep != 72 {
        return false;
    }
    let yes = if fast {
        tight::check(&p, &keys, &pick, &a, &w, &out, known, &mut idx)
    } else {
        tight::reference(&p, &keys, &pick, &a, &w, &out, known, &mut idx)
    };
    if !yes || idx[0] != 2 {
        return false;
    }
    proof {
        assert tight::head(pick, out, 0);
        tight::exact(p, keys, pick, a, w, out, known as int, 0, 4, 8, 80);
        tight::exact(p, keys, pick, a, w, out, known as int, 0, 5, 8, 80);
        tight::exact(p, keys, pick, a, w, out, known as int, 0, 4, 8, 79);
        assert tight::charges(p, pick, a, out, 0, 4, 8, 80);
        assert !tight::charges(p, pick, a, out, 0, 5, 8, 80);
        assert !tight::charges(p, pick, a, out, 0, 4, 8, 79);
    }
    let low = tight::witness(&p, &pick, &a, &out, &mut idx, true);
    low && idx[0] == 1
}
fn main() -> u8 {
    let a = example_pair(true);
    let b = example_pair(false);
    if a && b { 0u8 } else { 1u8 }
}
```

## API and proof

Pass the original arrays and `known` from `terms::solve` to
`tight::check`. Reuse the solver's mutable index slice. Its length
must match the port count. A successful return establishes
`tight::certified` and leaves the keep witness in `index[h]` for
each representative. To inspect the credit witness, call
`tight::witness(&p, &pick, &a, &out, &mut index, true)`. Passing
`false` selects keep. Check the Boolean result before reading the
indices. The standalone witness routine only checks the selected
equalities. Use the complete checker before relying on the theorem.

The checker first invokes `terms::check` and requires a successful,
unchanged known bound. The resulting `terms::covered` facts make
credit a lower bound on every member's depth and keep an upper bound
on every member's retained amount. For each side, the checker then
locates candidate rows and verifies their membership and equality.
The proof records a successful witness before reusing the slice.
The runtime compares keep using checked subtraction, avoiding an
overflowing intermediate sum.

The [proofs](src/tight.proof.mkt) establish both directions of
`tight::exact`. Sufficiency uses `terms::residual` and
`terms::bound` for each use. Necessity specializes the universal
charge to the member attaining each extremum. This is why loose
coverage alone is insufficient. The [negative cases](src/tight.mkt)
include understated credit and overstated keep that pass the parent
check, the opposite unsafe changes, changed sharing keys, short
scratch, the reserved sentinel and overflow.

## Native benchmark

The [driver](bench/src/main.mkt) builds synthetic pairs of rows. Each
pair shares one term. The first row attains credit 5 and the second
attains keep 80. Term construction is outside the clock. A timed
call checks coverage and both witnesses, checks the retained indices
and hashes the output. Both schedules use one scratch index per row.

The reference scans the remaining rows separately for each head and
each extremum. The indexed version scans all rows once per extremum
and directly updates the appropriate head slot. Both audit the
selected indices. The indexed checker takes linear time, including
coverage, with constant additional space. For n paired rows the
candidate searches alone make n(n+2)/2 comparisons in the reference
schedule and 2n in the indexed schedule.

On an arm64 host under concurrent build load, three process runs
with a 512 KiB stack limit gave the following batch medians. Each run
alternates the order of the two schedules across 12 pairs per size.
The driver checked every retained index and all 108 pairs had matching
checksums. Candidate counts exclude shared coverage and witness
audits. Timings include both.

| Rows | Heads | Calls per batch | Reference ms | Indexed ms | Indexed faster | Candidate checks per call, reference → indexed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 16 | 32,768 | 127 | 15 | 30/36 | 544 → 64 |
| 128 | 64 | 2,048 | 62 | 2 | 35/36 | 8,320 → 256 |
| 512 | 256 | 256 | 188 | 1 | 36/36 | 131,584 → 1,024 |

The clock has millisecond resolution. At 512 rows the indexed batch
ranged from 1 to 68 ms and the reference from 22 to 340 ms. These
measurements support the trend on this synthetic workload. The timing
noise and timer floor make exact speedup factors unreliable.

## Verification and reproduction

The library replayed 3,135 of 3,135 proof goals including dependencies,
197 in `tight`. The benchmark replayed 3,214 of 3,214. The worked
example above also compiled as a separate native program with 3,147 of
3,147 goals and ran successfully. As a negative control, weakening the
checker and changing the proof conclusions together in a disposable
copy left six goals open.

All 107 library and 108 benchmark tests and examples, including
dependencies, agreed across the interpreter, checked native,
AddressSanitizer and ThreadSanitizer runs. The interpreter covered
102 of 108 executable lines of the checker and 33 of 101 of the
benchmark driver. Timed paths ran separately in the release build.

With the evidence cache disabled, the locked release build reproduced
the executable and Ofuda hashes. Independent verification against
the published sources replayed all 3,214 goals with no search or cache
and regenerated the same executable byte for byte. This was a local
unreviewed rehearsal at stage S0 with the trusted Makoto back end.
Specification approval and external provider evidence remain separate.

Use pinned Makoto 0.2 tools on PATH from the repository root. The
commands copy only manifests and source directories for the abstract
dependencies. The extra log check detects stated example outcomes
that differ from execution.

```sh
set -e
work="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$work/no-elan"
base=examples/learn-stack-diagnostics/calls
tree="$work/calls"
p="$tree/remaining/tight"
b="$p/bench"
mkdir -p "$tree"
cp -R "$base/Kamotsu.toml" "$base/src" "$tree/"
for d in closure downstream strict remaining remaining/tight remaining/tight/bench
do
    mkdir -p "$tree/$d"
    cp -R "$base/$d/Kamotsu.toml" "$base/$d/src" "$tree/$d/"
done
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/tightbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$work/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$work/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$work/policy.toml"
kamotsu --package "$base/remaining/tight/bench" verify --policy "$work/policy.toml" --unreviewed "$bin.ofuda" "$bin"
demo="$tree/remaining/show"
mkdir -p "$demo/src"
sed -n '/^```makoto$/,/^```$/p' "$base/remaining/tight/README.md" | sed '1d;$d' > "$demo/src/main.mkt"
cat > "$demo/Kamotsu.toml" <<'TOML'
[package]
name = "tightdemo"
version = "0.1.0"
edition = "2027"
strict_dependencies = true

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[dependencies]
tight = { path = "../tight" }
remaining = { path = ".." }
callframes = { path = "../.." }
closure = { path = "../../closure" }
TOML
kamotsu --package "$demo" build --release --native-proofs --unreviewed
(ulimit -s 512 && "$demo/target/release/tightdemo")
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$work/run$trial"
done
```
