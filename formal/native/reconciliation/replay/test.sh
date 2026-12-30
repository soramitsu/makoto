#!/bin/sh
# Exercise the million-row replay without requiring a retained executable.
# No runtime option can replace the ten-line self-check hash. Verify that
# the production reader rejects this synthetic prefix before compiling a
# disposable copy pinned solely to it.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/reconciliation-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
mkdir -p src
cp "$here/Kamotsu.toml" .
cp "$here/src/"*.mkt src/
hash() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
manifest() {
    printf '{"format":1,"thread_cpu":true,"samples":6,"exit":0,"files":{"trials.csv":"%s","measurement.log":"%s"}}\n' \
        "$(hash trials.csv)" "$(hash measurement.log)" > manifest.json
}
for i in 1 2 3 4 5 6 7 8 9 10; do echo "test $i 0 mismatches"; done > prefix
cat > trials.csv <<'CSV'
trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns,makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns
1,MCR,1000000,312500,937500,1250000,1562500,2500000,7500000
2,CRM,1000000,312500,937500,1250000,1562500,2500000,7500000
3,RMC,1000000,312500,937500,1250000,1562500,2500000,7500000
4,MRC,1000000,312500,937500,1250000,1562500,2500000,7500000
5,RCM,1000000,312500,937500,1250000,1562500,2500000,7500000
6,CMR,1000000,312500,937500,1250000,1562500,2500000,7500000
CSV
cp prefix measurement.log
cat >> measurement.log <<'LOG'
6 samples x 1000000 receipts, 65535 rows per full chunk
all seven totals agree: (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)
Makoto: median 0.312 wall ns/receipt
Rust columns: median 0.938 wall ns/receipt
Rust receipts: median 1.250 wall ns/receipt
Makoto vs Rust columns: median paired speedup 3.000000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
Makoto vs Rust receipts: median paired speedup 4.000000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
Thread CPU time (diagnostic only)
Makoto: median 1.562 thread CPU ns/receipt
Rust columns: median 2.500 thread CPU ns/receipt
Rust receipts: median 7.500 thread CPU ns/receipt
Makoto vs Rust columns: median paired speedup 1.600000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
Makoto vs Rust receipts: median paired speedup 4.800000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
LOG
manifest
if "$here/../timing.sh" --archive "$tmp" > result 2> error; then
    echo 'production checker accepted an unpinned transcript' >&2
    exit 1
fi
grep -q 'self-check transcript' error || { cat error >&2; exit 1; }
pinned=d00755966600da97607167c42ab2f991fc0032acaf1ac1c2e61c88d20ce2fa7a
sed "s/$pinned/$(hash prefix)/" "$here/src/replay.mkt" > src/replay.mkt
"${KAMOTSU:-kamotsu}" --package "$tmp" build
replay() {
    "$tmp/target/debug/timing_replay" manifest.json trials.csv measurement.log "$@"
}
reject() {
    if replay > result 2> error; then
        echo "expected rejection for $1" >&2
        exit 1
    fi
    [ ! -s result ] && grep -q "$1" error
}
replay > result
jq -e '.faster and .totals == [199782,83800600,79651843,4148757,800218,1599865,10690050]
    and .wall.makoto.median_ns_per_receipt == 0.3125
    and .wall.rust_columns.median_paired_speedup == 3
    and .thread_cpu.rust_receipts.wins == 6' result >/dev/null
replay --shortest > concise
grep -Fq '"median_ns_per_receipt":0.3125,' concise
grep -Fq '"median_paired_speedup":3.0,' concise
jq -en --slurpfile a result --slurpfile b concise '
    def binary64: walk(if type == "number" then . * 1.0 else . end);
    ($a | binary64) == ($b | binary64)' >/dev/null
replay --mutations > controls
jq -e '. == {"timing_mutations":46, "synthetic_runs":2}' controls >/dev/null
cp manifest.json saved
sed 's/"format":1/"format":1,"format":2/' saved > manifest.json
reject format
sed 's/"exit":0/"exit":2/' saved > manifest.json
reject 'manifest exit'
cp saved manifest.json
cp trials.csv original
sed '2s/MCR/CRM/' original > trials.csv
reject digest
manifest
reject order
sed '2s/312500/9007199254740992/' original > trials.csv
manifest
reject nanoseconds
cp original trials.csv
sed '13s/0.312/0.313/' measurement.log > changed
mv changed measurement.log
manifest
reject 'line 13'
echo 'Reconciliation timing checks passed'
