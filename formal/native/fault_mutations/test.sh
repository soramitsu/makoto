#!/bin/sh
# Frozen outputs of the independent driver on a sparse, non-executable
# address space. A change to either selector or diagnostic must be visible.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fault-mutations.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/fault_mutations
else
    tool=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
bad() {
    if "$tool" "$@" > partial 2> log || [ -s partial ]; then
        echo "unexpected success or partial output for $*" >&2
        exit 1
    fi
    grep -q 'invalid diagnostic control' log
}
xxd -r "$here/tests/words.hex" image
for doc in core layout ranges; do jq -c ".$doc" "$here/tests/bindings.json" > "$doc"; done
cp "$here/cases.json" rules
: > selected
mkdir full
"$tool" all image core layout ranges rules selected full > names
jq -r '.[]|.[0]' "$here/tests/expected.json" > labels
cmp names labels
jq -r '.[]|@tsv' "$here/tests/expected.json" > rows
while IFS="$(printf '\t')" read -r label digest message; do
    test "$(shasum -a 256 "full/$label.dylib" | cut -c1-64)" = "$digest"
    printf '%s' "$message" | cmp - "full/$label.expected"
done < rows
mkdir guards subset
"$tool" guards image core layout ranges rules selected guards > filtered
tail -n +6 names | cmp - filtered
printf 'change-format-overflow-comparator\nwrong-stream\nwrong-stream\n' > selected
"$tool" all image core layout ranges rules selected subset > subset.list
printf 'wrong-stream\nchange-format-overflow-comparator\n' | cmp - subset.list
cmp subset/wrong-stream.dylib full/wrong-stream.dylib
bad all image core layout ranges rules selected subset
printf 'wrong-stream\n' > selected
bad guards image core layout ranges rules selected subset
printf 'unknown\n' > selected
bad all image core layout ranges rules selected subset
: > selected
jq '.symbols[0][2] += 4' layout > changed
bad all image core changed ranges rules selected subset
jq '.[0][3] = 0' ranges > changed
bad all image core layout changed rules selected subset
jq '.[0][5] += 1' rules > changed
bad all image core layout ranges changed selected subset
head -c 200 image > changed
bad all changed core layout ranges rules selected subset

printf 'error: decode ' > stdout
printf '2808\n' > stderr
printf 'decode 2808' > expected
"$tool" verdict wrong-status expected stdout stderr 1 0 > response
printf 'Rejected wrong-status\n' | cmp - response
bad verdict wrong-status expected stdout stderr 0 0
bad verdict wrong-status expected stdout stderr 1 1
bad verdict wrong-status expected stderr stdout 1 0
: > expected
bad verdict wrong-status expected stdout stderr 1 0
echo "Checked all 65 image edits and diagnostic strings, the 60 guard cases, selection and verifier failures."
