#!/bin/sh
# Check the literal FILES types against every original receipt before
# replaying the independent kernel proofs.
set -eu
usage() { echo 'Usage: sh files.sh --inputs DIR --reviewed DIR --work NEW_DIR'; }
inputs='' reviewed='' work=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
        --inputs) inputs=$2;;
        --reviewed) reviewed=$2;;
        --work) work=$2;;
        *) usage >&2; exit 2;;
    esac
    shift 2
done
if [ -z "$inputs" ] || [ -z "$reviewed" ] || [ -z "$work" ]; then usage >&2; exit 2; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
assets=$here/claims
goals=${S1_GOALS:-}
contracts=${S1_CONTRACTS:-}
identity=${RECEIPT_IDENTITY:-}
claims=${S1_CLAIMS_DRIVER:-}
if [ -z "$goals" ]; then goals=$(sh "$here/service_build.sh" s1_goals "$tmp"); fi
if [ -z "$contracts" ]; then contracts=$(sh "$here/service_build.sh" s1_contracts "$tmp"); fi
if [ -z "$identity" ]; then identity=$(sh "$here/service_build.sh" receipt_identity "$tmp"); fi
if [ -z "$claims" ]; then
    mkdir "$tmp/claims"
    sh "$assets/build.sh" "$tmp/claims" >&2
    claims=$tmp/claims/target/debug/s1_claims
fi
core=$tmp/files.json
rows=$tmp/files.ukehi
doc=$tmp/files.ofuda
prelude=$root/formal/lean/Makoto/Prelude.lean
library=$root/formal/lean/Makoto/V2.lean
source=$here/FilesReleased.lean
cp "$inputs/files.json" "$inputs/files.ukehi" "$reviewed/files.zip" "$tmp/"
cp "$assets/plans.json" "$assets/files.plan" "$assets/files.lean.in" "$tmp/"
mkdir "$tmp/evidence"
"$contracts" unpack files "$tmp/files.zip" "$tmp/evidence" >"$doc"
"$goals" --release files "$rows" "$doc" >/dev/null
request() {
    "$claims" files-input "$1" "$rows" "$2" "$3" "$4" "$5" >"$tmp/request"
}
plan() { "$claims" files "$tmp/request" "$tmp/plans.json"; }
receipt() { "$identity" receipt "$doc" "$1" "$prelude" "$tmp/evidence"; }
request "$core" "$doc" "$prelude" "$library" "$source"
plan >"$tmp/inventory"
receipt "$tmp/inventory" >/dev/null
# A changed type must still parse and reach the independent identity
# check. Never count an early error in the reader as a refused type.
refuse() {
    code=0
    "$@" >"$tmp/out" 2>"$tmp/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/error" ]; then
        echo "Expected a refusal from $1" >&2
        exit 1
    fi
}
change() { "$claims" files-change "$1" "$2" >"$tmp/changed"; }
change "$core" newline
request "$tmp/changed" "$doc" "$prelude" "$library" "$source"
refuse plan
for edit in rules order; do
    change "$rows" "$edit"
    refuse "$goals" --release files "$tmp/changed" "$doc"
done
for edit in assumptions short; do
    change "$doc" "$edit"
    refuse "$goals" --release files "$rows" "$tmp/changed"
done
change "$doc" base
request "$core" "$tmp/changed" "$prelude" "$library" "$source"
refuse plan
first=$("$claims" files-field "$doc" key)
change "$tmp/evidence/$first" space
mv "$tmp/evidence/$first" "$tmp/original"
mv "$tmp/changed" "$tmp/evidence/$first"
refuse receipt "$tmp/inventory"
mv "$tmp/original" "$tmp/evidence/$first"
change "$library" newline
request "$core" "$doc" "$prelude" "$tmp/changed" "$source"
refuse plan
change "$prelude" newline
request "$core" "$doc" "$tmp/changed" "$library" "$source"
refuse plan
i=0
while [ "$i" -lt 16 ]; do
    "$claims" files-weaken "$tmp/inventory" "$source" "$i" >"$tmp/changed"
    request "$core" "$doc" "$prelude" "$library" "$tmp/changed"
    plan >"$tmp/altered"
    refuse receipt "$tmp/altered"
    i=$((i+1))
done
receipt "$tmp/inventory" >/dev/null
mkdir -p "$(dirname "$work")"
mkdir "$work"
work=$(CDPATH='' cd -- "$work" && pwd)
mkdir "$work/lean"
"$claims" files-field "$tmp/inventory" audit >>"$tmp/files.lean.in"
sh "$root/formal/native/raw_runs/replay.sh" files "$root" "$tmp" "$work" 2 ''
request "$core" "$doc" "$work/lean/Makoto/Prelude.lean" "$work/lean/Makoto/V2.lean" "$work/lean/FilesReleased.lean"
plan >"$tmp/replayed"
cmp "$tmp/inventory" "$tmp/replayed"
for src in "$work"/lean/*.lean "$work"/lean/Makoto/*.lean; do
    case $src in
        */Makoto/*) actual=$root/formal/lean/Makoto;;
        *) actual=$here;;
    esac
    cmp "$src" "$actual/${src##*/}"
done
cmp "$inputs/files.json" "$core"
cmp "$inputs/files.ukehi" "$rows"
cmp "$reviewed/files.zip" "$tmp/files.zip"
cmp "$assets/plans.json" "$tmp/plans.json"
"$claims" files-field "$tmp/inventory" ids >"$work/ids.json"
base=$("$claims" files-field "$doc" base)
echo 'FILES proved all 16 original statements, including 8 files and 3 main questions.'
echo "Matched the ordered goals, evidence and base $base. Rejected 25 changes."
