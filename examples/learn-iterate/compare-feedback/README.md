# One feedback process, three observation schemes

[Run the Makoto example](src/main.mkt) to compare three forecasts
without giving any learner an equation or a list of possible models.
The same nonlinear update produces every clean example.

| State | Next state |
| ---: | ---: |
| 0 | 4 |
| 2 | 4 |
| 4 | 0 |

Starting at 2 gives `2 → 4 → 0 → 4 → 0 → 4`. The fifth step is 4.

* [Exact transitions](../freeform/README.md) determine that answer.
  The example uses the bytes `[0, 1, 2, 4]` as a catalog. The result
  is ID 3, which denotes the byte 4. State 1 is in the catalog but
  has no observed successor. The learner must abstain on that query.
* [Sparse reports](../consensus/README.md) say twice that starting
  at 2 leads to 0 after two steps and twice that starting at 0
  leads to 4 after three steps. A fifth report claims 99 instead
  of 0. At most one report can be wrong. Both repeated endpoints
  are forced. Joining them proves the five-step answer without
  observing any one-step pairs. The returned update table is one
  possible explanation. Its intermediate states need not be unique.
* [Scalar prediction](../envelope-fit/README.md) uses the three exact
  pairs again. The smallest compatible slope bound is 2. Under that
  bound the output at 1 can be anywhere in `[2, 6]`. Its minimax
  midpoint is 4 with worst-case error 2. Without the bound, the
  observations place no restriction on this output.

The program checks both implementations of each query. Exit codes 1,
2 and 3 identify a failed exact, sparse or scalar check. Zero means
all six passed. Follow the links for the separate native benchmarks
and proof assumptions.

The unreviewed S0 release replayed all 1,347 obligations, including
library dependencies. The interpreter, checked native, ASan and TSan
agreed on all 69 cases, including the six new examples. Interpreter
coverage was 29/38 driver lines. The release program returned zero
under a 512 KiB process stack limit. This build trusts the native
backend.

## Run in a temporary directory

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
for name in freeform consensus envelope-fit compare-feedback
do
    mkdir -p "$out/$name"
    cp -R "examples/learn-iterate/$name/src" "examples/learn-iterate/$name/Kamotsu.toml" "$out/$name/"
done
p="$out/compare-feedback"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/comparefeedback"
(ulimit -s 512 && "$bin")
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$p" build --release --native-proofs --locked --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = []' > "$out/nocaps.toml"
kamotsu --package examples/learn-iterate/compare-feedback verify --policy "$out/nocaps.toml" --unreviewed "$bin.ofuda" "$bin"
```
