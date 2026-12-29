#!/bin/sh
# Check all alignment inputs and edits using synthetic observer responses.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/memory_guards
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

"$bin" alignment >plan
test "$(digest plan)" = 94b4f88fde65b6c389bd3e7677b80f2b628f9095f008b26c1152904e61dd7a35
"$bin" edits "$fixtures/rows.json" "$fixtures/sources.json" >edits
cmp edits "$fixtures/edits.json"
sed 's/PSTATE.EL != EL0/PSTATE.EL == EL0/' "$fixtures/sources.json" >bad
reject 'bad mutation PSTATE.EL != EL0' edits "$fixtures/rows.json" bad
sed 's/not(zaligned)/not(zaligned) not(zaligned)/' "$fixtures/sources.json" >bad
reject 'bad mutation not(zaligned)' edits "$fixtures/rows.json" bad
sed 's/A == 0b1/A == 0b0/' "$fixtures/sources.json" >bad
reject 'bad mutation A == 0b1' edits "$fixtures/rows.json" bad

reasons=$fixtures/reasons.json
gzip -dc "$fixtures/partitions.json.gz" >observations
"$bin" check "$reasons" observations >out
cmp out "$fixtures/report.txt"
sed 's/0,1,true/1,1,true/' observations >bad
reject 'changed aligned partition' check "$reasons" bad
sed 's/null,null/[],null/' observations >bad
reject 'missing abort' check "$reasons" bad
sed 's/null,null/null,[]/' observations >bad
reject 'unexpected alignment reference' check "$reasons" bad
printf '[]' >bad
reject 'wrong alignment census' check "$reasons" bad
reject 'wrong guard census' check bad observations
sed 's/requested CreateAccDescGPR argument 2//' "$reasons" >bad
reject 'accepted changed input inverted privilege' check bad observations
sed 's/missing fault check/unrelated/' "$reasons" >bad
reject 'wrong rejection for inverted Sail guard: unrelated' check bad observations
sed 's/SCTLR_EL1.A//' "$reasons" >bad
reject 'accepted changed input _get_SCTLR_EL1_Type_A' check bad observations
echo 'Checked 2,560 alignments and 18 input changes against synthetic observations.'
