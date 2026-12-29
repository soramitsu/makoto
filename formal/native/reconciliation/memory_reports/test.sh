#!/bin/sh
# Exercise the parser and verdicts without needing the retail proof archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/memory_reports
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

"$bin" plan >edits
cmp edits "$fixtures/edits.json"
"$bin" controls "$fixtures/observations.json" >out
cmp out "$fixtures/controls.txt"
sed 's/missing object ConditionCoverage//g' "$fixtures/observations.json" >bad
reject 'accepted changed input missing object' controls bad
sed 's/missing object ConditionCoverage/stale/g' "$fixtures/observations.json" >bad
reject 'wrong rejection for missing object: stale' controls bad
printf '[]' >bad
reject 'incomplete memory controls' controls bad

reports=$fixtures/reports.json
test "$("$bin" verify "$reports")" = 48
sed 's/MemoryCallsRun/MemoryCallsOther/' "$reports" >bad
reject 'incomplete extension reports' verify bad
for row in Bound:bound Proof:committed UXTX:reached Alignment:scheduleAt Parts:collectEq \
           Lower:drove Sites:exactCalls Run:retail Controls:unitBoundary; do
    sed "s/\\.${row#*:}'/.changed'/" "$reports" >bad
    reject "missing theorem in ${row%:*}" verify bad
done
sed "s/\\.simulation' depends on axioms: \\[propext, Classical.choice, Quot.sound/.simulation' depends on axioms: [propext, Classical.choice, sorryAx/" "$reports" >bad
reject 'unexpected dependency for simulation' verify bad
sed 's/"MemoryCalls":""/"MemoryCalls":"warning: extra output\\n"/' "$reports" >bad
reject 'unexpected Lean output MemoryCalls: warning: extra output' verify bad
sed 's/"MemoryCalls":""/"MemoryCalls":"outside"/' "$reports" >bad
reject 'unexpected Lean output MemoryCalls: outside' verify bad
echo 'Checked 48 synthetic axiom reports, 12 evidence controls and all nine theorem groups.'
