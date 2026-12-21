# Stack bounds across callback providers

There are two checks in this directory.

* [The boxed-tree benchmark](bench/src/main.mkt) runs Makoto providers
  from two independent path packages. Each provider has to prove the
  same contract. The native graph includes both implementations.
* [The cross-image checker](external/README.md) follows an actual
  indirect call in macOS libc into two possible libxml2 callback
  bodies. Its result is conditional on the specified target set.

## Provider contract and optimization

The [histogram module](src/bins.spec.mkt) builds a prefix table of
saturating sums for 256 byte-sized bins. Given any valid histogram,
table and byte key, both providers must return the table entry for
that key. The [scan provider](scan/src/scan.mkt) computes the sum from
the histogram on every call. Its loop maintains equality with the
table at the current position. The [indexed provider](index/src/index.mkt)
uses the precomputed table in one lookup. The 256-entry setup cost
is paid once per pair outside both timed batches. This is a benchmark
of repeated queries against a fixed profile.

The Makoto 0.2 compiler used here rejects function types with E0207.
The host therefore selects a provider through a two-variant enum.
Package checks run independently and the application is compiled as a
whole. The measured binary has no dynamically loaded Makoto code. An
unknown native implementation would need its own checked graph.

Each turn takes a key from 0 through 127 and calls the selected provider
for that key and the key plus 127. The answers become the supply and
demand of a leaf in a real [pooled boxed tree](../learn-stack-reuse/README.md).
The host scores and reclaims the entire chain. Each repetition runs a
left chain and a zigzag chain with different key streams. The clock
includes dispatch, tree construction, scoring, cleanup and checking
the score bytes against the table. Checksums must match between policies.
The all-keys test additionally exercises all 256 byte values. A scratch
negative control replacing the indexed result with zero failed the
provider postcondition.

## Native stack check

| Entry | Bodies | Rows | Own frame | Peak SP displacement |
| --- | ---: | ---: | ---: | ---: |
| `turn` · `_mk_fn9` | 1 | 214 | 16 B | 16 B |
| `batch` · `_mk_fn10` | 2 | 325 | 160 B | 176 B |

The strict [stack walker](../learn-stack-walk/README.md) checked the
unedited `dyld_info` listing of the measured macOS ARM64 release.
Its raw file SHA-256 was
`5273f286dd736e2438aa2f5a8f1959b45c02d5caa61dda5dd69efb3ecbde7815`.
The compiler inlined both providers in `turn`. The batch has two
direct calls to that body. No unknown sites or external stack
allowances remain. The smaller `framecli` decoder rejected a `tst`
instruction in this release. The existing walker recognizes it.
Inspect the symbols again when source or build settings change.

The bound starts after provisioning the box pool and fitting the
table. Final system frees, clock reads and printing occur outside the
batch. Omitting the turn body or selecting the larger `run` entry at
`_mk_fn12` fails strict checking. Source contracts prove the provider
equation and pool accounting. The benchmark checks the chosen leaf
and end-to-end score at runtime. The machine-level statement concerns
stack pointer displacement for these entries, with the compiler,
disassembler and walker’s instruction decoder in the trusted base.

## Reproduce

Run from the repository root using the Makoto 0.2 tools on PATH.

```sh
set -e
work=$(mktemp -d)
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$work/no-elan"
for part in learn-stack-reuse learn-stack-bound learn-stack-walk learn-stack-walk/cli \
            learn-stack-plugins learn-stack-plugins/scan learn-stack-plugins/index learn-stack-plugins/bench; do
    mkdir -p "$work/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$work/$part/"
done
p="$work/learn-stack-plugins"
cp -R examples/learn-stack-plugins/plans "$p/"
for part in . scan index bench; do
    kamotsu --package "$p/$part" check
    kamotsu --package "$p/$part" proof-coverage --report "$work/$part-coverage.json"
    kamotsu --package "$p/$part" test --native --sanitize
done
kamotsu --package "$p/bench" build --release --native-proofs --unreviewed
bin="$p/bench/target/release/pluginbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "alloc", "time"]' > "$work/policy.toml"
kamotsu --package "$p/bench" verify --policy "$work/policy.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$work/first"
cp "$bin.ofuda" "$work/first.ofuda"
kamotsu --package "$p/bench" build --release --locked --native-proofs --unreviewed
cmp "$bin" "$work/first"
cmp "$bin.ofuda" "$work/first.ofuda"
kamotsu --package "$work/learn-stack-walk/cli" build --release --native-proofs --unreviewed
walker="$work/learn-stack-walk/cli/target/release/walkcli"
dyld_info -arch arm64 -uuid -disassemble "$bin" > "$work/listing.txt"
"$walker" "$work/listing.txt" "$p/plans/turn.plan"
"$walker" "$work/listing.txt" "$p/plans/plugin.plan"
if "$walker" "$work/listing.txt" "$p/plans/missing.plan"; then exit 1; fi
if "$walker" "$work/listing.txt" "$p/plans/system.plan"; then exit 1; fi
for run in 1 2 3; do
    (ulimit -s 512 && "$bin") > "$work/pairs-$run.txt" || exit 1
done
```

## Results

The table reports separate package checks. Dependency obligations and
examples occur in multiple rows. Each native, ASan and TSan run agreed
with the interpreter. The local unreviewed release verified from source,
and the locked build reproduced both artifacts byte for byte.

| Package | Replayed / total | Tests and examples |
| --- | ---: | ---: |
| Histogram | 79 / 79 | 5 |
| Scan | 99 / 99 | 7 |
| Index | 89 / 89 | 7 |
| Boxed benchmark | 635 / 635 | 23 |
| [Cross-image checker](external/README.md) | 2,491 / 2,491 | 125 |

Three launches on an Apple M2 Ultra with macOS 27.3 and a 512 KiB
shell stack limit provided 36 pairs per shape. Each pair used the
same histogram and key seed and alternated the order of the providers.
All 108 pairs returned matching checksums. The times are separate
column medians. Ratios use the median of the individual scan/index
ratios.

| Nodes | Repetitions | Scan | Index | Paired ratio | Index faster |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 262,144 | 1,317.5 ms | 3 ms | 354.5× | 36 / 36 |
| 31 | 65,536 | 479 ms | 101 ms | 4.33× | 34 / 36 |
| 131,072 | 16 | 176 ms | 170 ms | 1.07× | 19 / 36 |

The host was heavily loaded. The indexed singleton batches took
2–140 ms and the clock has millisecond resolution. The direction of
the singleton result was consistent, but its exact ratio is unreliable.
On the largest trees, traversal dominates the two provider calls and
there was no clear timing advantage.
