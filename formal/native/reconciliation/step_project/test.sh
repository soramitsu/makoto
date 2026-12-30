#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/step_project
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    message=$1
    shift
    code=0
    "$bin" "$@" >stdout 2>stderr || code=$?
    test "$code" = 1
    test ! -s stdout
    test "$(cat stderr)" = "$message"
}
set -- --evidence e --snapshot s --sail-source d --output out --lean-bin l
"$bin" options "$@" --archive a >./options
"$bin" options "$@" --runtime r --gmp g --jobs=5 --correspondence >live
jq -e '.jobs == 5 and .correspondence and .runtime == "r" and .gmp == "g"' live >/dev/null
reject 'choose one to five workers' options "$@" --archive a --jobs 0
reject 'supply either --archive or both --runtime and --gmp' options "$@" --runtime r
reject 'supply either --archive or both --runtime and --gmp' options "$@" --gmp g --archive a
reject '' options "$@" --archive a --other
reject 'unexpected boot request' boot options
printf '{"request_sha256":"wrong","result":"abc"}' >checked
reject 'different verified boot image' expected checked

# Original order and printed declarations. Only the two generated sources
# and the results of the compiler and execution are modeled for this check.
cp "$here/fixtures/heap-plan.json" heap-plan
printf '%s\n' '-- fixture' >HeapObserved.lean
cp HeapObserved.lean HeapFirstData.lean
"$bin" sources . "$here/.." >./sources
test "$(digest prints)" = 8a4fe59b5212a60a0d778b292c556b724a4b553ef018da78a1fa01cd05bc437e
test "$(digest sources)" = 643927a9666be981b86b4abb9d5f09389bf9b7a9b67d42ca58229c7a019cc4b3
for name in RetailDecode RetailDelta RetailBytes RetailBackend RetailRunner; do
    cp "$here/../$name.lean" .
    echo "$name" >>expected
done
"$bin" runner sources . >actual
cmp expected actual
printf ' ' >>RetailRunner.lean
reject 'changed RetailRunner' runner sources .
printf '{"version":"fixture","modules":{"seed":{}},"reports":387}' >seed
jq 'map_values({theorems:(.[1]|split(" "))})' prints >complete
cp complete proved
printf wrong >version
reject 'incomplete step qualification' verified .
printf fixture >version
jq 'to_entries | reverse | from_entries' complete >proved
reject 'incomplete step qualification' verified .
cp complete proved
"$bin" verified . >./verified
jq -e '.reports == 286 and (.modules|length) == 35' verified >/dev/null
printf '{}' >files
printf '{"steps":20069979}' >execution
printf '{"value":18446744073709551615}' >counts
cp "$here/../step_controls/fixtures/expected.json" controls
"$bin" complete . . >summary
test "$(digest report.json)" = 33e09962ec86ce5da8460e8cfb4f48f3b3a4356b58aab39154d4d42b4f06c388
test "$(cat summary)" = 'Checked 20069979 instructions, 286 additional theorem reports and 20 mutations.'
reject '' complete . .
printf '[[0,0,1]]\nx' >slices
reject 'wrong caller piece count' pieces . .
printf '1g' >hex
reject '' damaged hex
echo 'Checked 35 proof sources, 286 declaration targets, runner inputs and report refusals.'
