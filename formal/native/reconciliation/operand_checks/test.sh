#!/bin/sh
# Synthetic symbolic paths, guarded control stack cases and axiom reports.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/operand_checks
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

"$bin" expressions >expressions
test "$(digest expressions)" = d200a8aa904acbee36603f7147c81667bbca29da3210e71a04951eaffa94496c
"$bin" features "$fixtures/features.json" >features
test "$(digest features)" = 0012a91188eba27d6c2ff333157d8f8901c3905bc83f49e84f0475ba1d6fb764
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
for edit in 's/paired/cut/' 's/propext/sorryAx/' '$d' '1d' 's/retail/other/'; do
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
