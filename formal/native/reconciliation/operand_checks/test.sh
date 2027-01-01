#!/bin/sh
# Synthetic symbolic paths, guarded control stack cases and axiom reports.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/operand_checks-bin
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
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

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

"$bin" expressions >expressions.out
test "$(digest expressions.out)" = d200a8aa904acbee36603f7147c81667bbca29da3210e71a04951eaffa94496c
"$bin" features "$fixtures/features.json" >features.out
test "$(digest features.out)" = 0012a91188eba27d6c2ff333157d8f8901c3905bc83f49e84f0475ba1d6fb764
sed 's/zPSTATE.zEL/zEL0/' "$fixtures/features.json" >bad
reject 'missing or ambiguous GCS edit' features bad

test "$("$bin" operands "$fixtures/reports.json")" = ok
test "$("$bin" prefixes "$fixtures/prefixes.txt")" = ok
test "$("$bin" halt "$fixtures/halt.txt")" = ok
test "$("$bin" general "$fixtures/general.json")" = ok
sed 's/BranchOperandsBound/Other/' "$fixtures/reports.json" >bad
reject 'missing operand reports' operands bad
sed 's/propext/sorryAx/' "$fixtures/reports.json" >bad
reject 'unexpected theorem list or assumptions' operands bad
sed 's/landing/wrong/' "$fixtures/halt.txt" >bad
reject 'different terminal branch conclusions or assumptions' halt bad
for edit in 's/paired/cut/' 's/propext/sorryAx/' "\$d" '1d' 's/retail/other/'; do
    sed "$edit" "$fixtures/prefixes.txt" >bad
    reject 'different prefix conclusions or assumptions' prefixes bad
done
sed 's/BranchTransfer/other/' "$fixtures/general.json" >bad
reject 'missing general branch proof' general bad
sed 's/propext/sorryAx/' "$fixtures/general.json" >bad
reject 'unexpected theorem or assumptions for BranchArbitrary' general bad
sed 's/landing/retail/' "$fixtures/general.json" >bad
reject 'unexpected theorem or assumptions for BranchTransfer' general bad

"$bin" controls "$fixtures/controls.json"
"$bin" controls "$fixtures/archive.json"
for edit in 's/228/224/' 's/false,"different bit/true,"different bit/' \
            's/30 64 4/30 64 0/' 's/bad GCS EL/unrelated/'; do
    sed "$edit" "$fixtures/controls.json" >bad
    reject 'changed operand observation' controls bad
done
sed 's/changed operand replay/stale/' "$fixtures/archive.json" >bad
reject 'changed operand pin control' controls bad
for edit in 's/\[20,/[19,/' 's/recordLink/noRecord/' 's/pointerOrigin/new/'; do
    sed "$edit" "$fixtures/archive.json" >bad
    reject 'changed GCS controls' controls bad
done

# Keep callback order for the serial worker. Static sources come only from
# the local checkout, and projected sources cannot replace a dependency.
reader_root=$here/..
"$bin" replay-plan "$reader_root" >agenda
test "$(digest agenda)" = b2c4a2e84c486050adef5e79b9727465c3b346b11677ed0c0a80ae2a6716c23b
"$bin" replay-options --out 'fresh dir' --lean-bin tools --observations data --bundle parent \
    --trusted-objects base --memory-objects mem --branch-objects more --jobs 20 >options
test "$(cat options)" = '{"branch-objects":"more","bundle":"parent","jobs":"20","lean-bin":"tools","memory-objects":"mem","observations":"data","out":"fresh dir","trusted-objects":"base"}'
set -- replay-options --out dest --lean-bin tools --observations data --bundle base
reject '' "$@" --jobs 0
reject '' "$@" --jobs 21
reject '' "$@" --memory-objects dir
reject '' "$@" --branch-objects dir
reject '' "$@" --unknown
reject '' "$@" --out twice
mkdir recorder_checks operand_checks
cp "$reader_root/recorder_checks/proofs.json" recorder_checks/
cp "$here/extensions.json" operand_checks/
echo ' ' >>operand_checks/extensions.json
reject '' replay-plan .
cp "$here/extensions.json" operand_checks/
echo ' ' >>recorder_checks/proofs.json
reject '' replay-plan .
jq -c '.generated + ["BranchOperands","BranchOperandsObserved","BranchOperandsBound","BranchOperandsRun","BranchOperandsControls"] | map({key:.,value:"-- generated\n"}) | from_entries' agenda >projections
jq -cn '[range(827) | {key:("Prior"+tostring),value:null}] | from_entries' >prior
"$bin" replay-sources "$reader_root" projections prior >joined
jq -e 'length == 56 and .EmulatorReadback == "-- generated\n"' joined >/dev/null
jq -jr '.BranchHalt' joined >body
cmp "$reader_root/BranchHalt.lean" body
jq 'del(.Prior0) + {"BranchHalt":null}' prior >changed
reject '' replay-sources "$reader_root" projections changed
jq 'del(.Prior0) + {"EmulatorReadback":null}' prior >changed
reject '' replay-sources "$reader_root" projections changed
jq 'del(.RegisterTables) + {"BranchHalt":"-- forged"}' projections >changed
reject '' replay-sources "$reader_root" changed prior
reject 'changed operand replay' replay-count "$reader_root" "$fixtures/reports.json"
if [ -n "${MAKOTO_TEST_REGENERATED:-}" ]; then
    test "$("$bin" replay-count "$reader_root" "$MAKOTO_TEST_REGENERATED/reports.json")" = 426
fi
