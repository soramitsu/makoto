#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/checked_buffers
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$tmp"
reject() {
    if "$bin" "$@" > invalid 2> log; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s invalid && test -s log
}
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

for mode in begin reserve patch write_paths read_paths; do
    jq -c --arg mode "$mode" '.[$mode]' "$fixtures/blocks.json" > packet
    "$bin" "$mode" packet > "$mode"
    jq -c '.code[0]=0' packet > bad
    reject "$mode" bad
    jq -c '.code|=.[0:-1]' packet > bad
    reject "$mode" bad
done
jq -e '.[0]==33 and (.[1]|length)==33' begin >/dev/null
jq -e '.[0]==18 and (.[1]|length)==18' reserve >/dev/null
jq -e '.[0]==97 and (.[1]|length)==97' patch >/dev/null
jq -e '.[0]==[[1,0,0,0,0,0,0,0,null],[1,null],[null]] and (.[1]|length)==118' write_paths >/dev/null
jq -e '.[0]==[[0,1,2,3,4,5,6,7],[0],[]] and (.[1]|length)==91' read_paths >/dev/null
for change in '.target+=4' '.memmove=[]' '.code[86]=0' '.code[111]=0'; do
    jq -c ".patch|$change" "$fixtures/blocks.json" > bad
    reject patch bad
done
for change in '.code[130]+=1024' '.code[131]-=1024'; do
    jq -c ".write_paths|$change" "$fixtures/blocks.json" > bad
    reject write_paths bad
done

jq -c --slurpfile w write_paths --slurpfile r read_paths \
    '{encoder:.[0],write:$w[0][0],read:$r[0][0]}' "$fixtures/wrappers.json" > array
jq -c '{finish_field:.[1],seal:.[2]}' "$fixtures/wrappers.json" > fields
"$bin" arrays array "$here/../Arrays.lean.inc" > ArrayCandidate.lean
"$bin" fields fields "$here/../FieldMarks.lean.inc" > FieldMarksCandidate.lean
test "$(digest ArrayCandidate.lean)" = e39b3cadf458f379ae7e62c6846edf3efd6f274b6ad7716f4f3b5d635780cb51
test "$(digest FieldMarksCandidate.lean)" = 0e9da2c5c1bdc8f2d8f967e8dedb0f3404fee8b1862f3cc7c18bfb364da0b80f
for change in '.read[0][7]=0' '.write[0]|=.[1:]' '.encoder[0]=8'; do
    jq -c "$change" array > bad
    reject arrays bad "$here/../Arrays.lean.inc"
done
jq -c '.seal|=.[1:]' fields > bad
reject fields bad "$here/../FieldMarks.lean.inc"
"$bin" fields-release fields "$here/../FieldMarks.lean.inc" "$here/../release/FieldRelease.lean.inc" > release
{ cat FieldMarksCandidate.lean; echo; cat "$here/../release/FieldRelease.lean.inc"; } | cmp - release

# Mutation requests carry the original and changed image bytes separately.
echo '{"fns":[{"name":{"module":"payload","name":"put_span"}}]}' > core
echo '[[0,96,4,4]]' > ranges
"$bin" metadata core ranges | jq -e '.fns[0].name=="put_span" and .entries==[[0,96,4,4]]' >/dev/null
echo '{"id":0,"key":"payload::put_span","label":"target","check":"put_span","target":128,"args":[]}' > case
echo '{"imports":[[192,"_memcpy"],[208,"_memmove"]],"probes":[]}' > linkage
printf '\000\000\000\000\010\000\000\224' > program
"$bin" prepare case ranges program linkage > request
test "$(sed -n '1p' request)" = put-span
test "$(sed -n '2p' request)" = 'Rejected put_span target'
sed '1,2d' request | jq -e '.code==[2483027976] and .base==96 and .target==128 and .memcpy==[192]' >/dev/null
for change in '.[0][3]=8' '.[0][2]=1' '.+=.'; do
    jq -c "$change" ranges > bad
    reject prepare case bad program linkage
done
reject metadata core ranges extra
echo 'Checked array, nested field and mutation request tests passed'
