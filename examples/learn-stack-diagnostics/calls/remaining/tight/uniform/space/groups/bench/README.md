# Checking a stack report for every group

The [native driver](src/main.mkt) checks all three values and all
three attaining row indices in every [group report](../README.md).
A two-group example tests the exact final sample boundary, one
missing sample and one extra sample. Additional examples check
the transition between group sizes, a valid individual result
and a report with the right extrema but a wrong witness.

The timed workload has 1,635 groups and 3,715 cases. It uses the
inventory's counts of shared and individual groups. The assignment
of cases, stack dimensions and every displacement are **synthetic**.
The first 274 groups have five cases each, the next 328 have four
and the last 1,033 have one. Each case has three samples, starting
and ending at zero.

For group g the first case has a peak of 128 + 16 × (g mod 16)
bytes and 512 bytes of room. In shared groups the second case has
a 32-byte peak and 32 bytes of room. The third reaches 96 with
80 available. Later cases reach 96 with 512 available. Thus a
shared group has its highest peak at row zero, its least room at
row one and its worst shortfall of 16 bytes at row two. Individual
groups fit. The driver rejects a wrong result anywhere in the batch.
These fixtures cannot establish an XNU provider's real peak, entry
room or execution coverage.

Each timing line reports groups, cases, samples, passes and elapsed
milliseconds. Each pass includes the report checks. Setup and the
boundary examples run before the timer.

## Qualification and timing

Native replay accepted all 529 goals including dependencies. All
15 tests and examples agreed in the interpreter, checked native
build, ASan and TSan. The examples exercised 57/175 executable
driver lines. The release also exercises the heap setup and timing
loops. Independent stage S0 verification of the unreviewed release
regenerated all 529 goals and reproduced the executable byte for byte.

Across three launches of four batches each on a heavily loaded
M2 Ultra, 1,024 passes took 32–383 ms per batch. The median was
**151.37 µs per pass** for 1,635 groups, 3,715 cases and 11,145
samples. The broad range limits comparisons with separately timed
workloads.

## Reproduce

Run from the repository root with the pinned Makoto 0.2 tools.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
s=examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space
for d in . groups groups/bench
do
    mkdir -p "$out/space/$d"
    cp -R "$s/$d/src" "$s/$d/Kamotsu.toml" "$out/space/$d/"
done
b="$out/space/groups/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/groupbench"
printf '%s\n' '[capabilities]' 'allow = ["alloc","io","time"]' > "$out/policy.toml"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$s/groups/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
shasum -a 256 -c "$out/first.sha"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    cat "$out/time$i"
done
```

A successful release exits with code zero. Codes 1, 2, 3 and 4
indicate a buffer size or allocation problem, failed fixture
construction, a bad timed report or clock, and failed boundary
examples respectively. The 512 KiB limit applies only to the
benchmark process.
