# Check a provider bank once for several capacities

This [native example](src/main.mkt) uses synthetic continuation graphs
to exercise [the per-transfer checker](../README.md#supplying-provider-evidence)
without a system image. These programs demonstrate the format. They do
not describe any of the missing XNU providers.

## Worked example

A normal call has 48 bytes live on entry to its owner and another 16
live at the call. The provider allocates 16, releases it and returns.
Its total charge is 80 bytes. Another exit holds 32 bytes in its owner
and enters a closed loop without using any more stack. A return from
this second provider would violate the restoration rule.

The driver supplies the two programs as consecutive ranges in a step
array and a parallel depth array. Branch targets are relative to the
start of each program. A receipt selects one range, names its matched
port and gives a local peak with `held = usize::MAX`. Reusing a range
is allowed when the same projection covers both obligations.

`quote` computes the maximum of the per-port charges, remembers
an index attaining it and calls `frontier::provide` at that capacity.
The result for the example is 80. A missing receipt, an invalid return
or overflow gives `usize::MAX`. The driver checks that 80 passes and
79 fails.

The [proof](src/main.proof.mkt) shows that the assigned charges remain
within any larger capacity. No smaller room can cover the receipt
at the recorded index. Reuse applies to the same immutable inputs,
including incoming labels, ports, candidate reports, steps and depth
arrays. It establishes a minimum for those declared reports, which
can overestimate actual use. A host must also cover its own known
peak. Authenticity of every provider projection, including which
programs may run at a given port, is a separate premise.

## Checks and benchmark

The driver replayed 1,598 obligations, including dependencies.
All 60 cases agreed across interpreter, checked native, ASan and
TSan runs. Interpreter coverage was 48/118 driver lines, excluding
the timed path. A frozen rebuild reproduced both artifacts.
Independent verification regenerated and checked the evidence under
the unreviewed S0 profile with a trusted native backend.

The benchmark uses 64 synthetic calls with suspended depths of 0
through 112 bytes in 16-byte increments, each using the same closed
32-byte provider. It checks all 256 capacities individually against
the threshold of 144 bytes before timing. Each batch makes 65,536
queries. The reference checks the bank on every query. The optimized
version recomputes the quote once per 16 queries, for 4,096 checks.
Four processes alternated the two implementations. All 32 paired
checksums matched. Median time was 256 ms for the reference and 6 ms
for reuse. Reuse was faster in 31 pairs. The host was busy, with
reuse timings ranging from 3 to 147 ms.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
mkdir -p "$out/calls/providers"
for part in calls calls/providers
do
    cp -R "examples/learn-stack-diagnostics/$part/src" "examples/learn-stack-diagnostics/$part/Kamotsu.toml" "$out/$part/"
done
b="$out/calls/providers"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/providers"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/providers" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3 4
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```
