# Repeated stack-budget queries

[This native Makoto driver](src/main.mkt) compares two ways of
answering many questions about the same fixed set of numerical
provider requirements. One implementation inspects the representative
rows for each question. The other calls [`uniform::scan`](../README.md)
once, then checks the resulting extrema with `uniform::fits`.

The inventory is **synthetic**. Its 3,715 rows include 1,635 heads.
One head retains 1,488 bytes and another has zero incoming credit.
The driver exercises both limiting cases. No XNU execution, provider
model or authentication enters this benchmark. Use the separate
[offline inventory run](../../../../README.md#reproduce) to obtain the
actual aggregate numerical requirements of the pinned projection.

## Example

`boundary` has two open groups, a shared use and an already paid
row. The maximum retained displacement is 48 and minimum credit is
four. A provider needing four bytes and peaking at 16 fits room 64.
The tests also exercise insufficient room, excess need, an
unrepresentable sum and a reserved room value.

## Method

The driver varies the proposed extra peak between 1 and 64,
the proposed incoming requirement between zero and one, and the
available room between an exact fit for that peak and a one-byte
shortfall. Every timed answer must match its expected Boolean.
Exactly one out of every four queries should pass. A failed check
or timer exits with status 3. Exit 1 indicates insufficient storage
and exit 2 indicates fixture setup failed.

Both implementations receive the same sequence of query types.
They alternate which one runs first. Each launch prints six rows
giving pair index, direct and cached query counts, then direct and
cached elapsed milliseconds. Divide each duration by its own
query count. Initial table preparation and summary construction are
outside the timed batches. The cached cost applies to an unchanged,
already checked inventory. Recompute the summary after any change.
The direct scan is O(rows) per query. A cached query is O(1)
after a single O(rows) pass.

## Results

Three release launches with a 512 KiB stack on a heavily loaded
Apple M2 Ultra passed all 18 timing pairs. Median direct time was
611 ms for 16,384 questions, about 37.29 µs each. Median cached
time was 489 ms for 16,777,216 questions, about 29.15 ns each.
Direct batches ranged from 212 to 851 ms and cached batches from
281 to 760 ms. These timings exclude the initial validation and
summarization. They describe repeated numerical queries only.

All 3,316 source obligations replayed, including dependencies.
Independent verification regenerated the same unreviewed native
executable under stage S0. The interpreter, checked native build,
ASan and TSan agreed on all 122 tests and examples. Interpreter
coverage was 27/104 driver lines. Native `main` exercises the heap
setup and large timing loops.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
src=examples/learn-stack-diagnostics/calls
rel=remaining/tight/uniform
for d in . strict downstream closure remaining remaining/tight "$rel" "$rel/bench"
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/$rel/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/uniformbench"
printf '%s\n' '[capabilities]' 'allow = ["io","alloc","time"]' > "$out/policy.toml"
kamotsu --package "$src/$rel/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    cat "$out/time$i"
done
```
