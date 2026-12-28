#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/reader_domains
else
    bin=$1
fi
model=$here/../container_domains.lean.inc
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
reject() {
    if "$bin" "$1" "$2" "$model" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo 'Unexpected reader call acceptance' >&2
        exit 1
    fi
    grep -Fxq 'invalid linked reader domain' "$temp/error"
}
xxd -r -p "$here/fixture.hex" > "$temp/body"
"$bin" "$here/fixture.json" "$temp/body" "$model" > "$temp/original"
test "$(digest "$temp/original")" = 731a435949c6430d36dfc6269b469f9b68fc2206edfa78b3b9ba37e1a095c4b8
jq -e '(.[0].sites|length)==16 and (.[0].excluded_fixture_sites|length)==3' "$temp/original" > /dev/null

# ABI and descriptor loan, private slot, cursor provenance and guard state.
for change in '.observed[0][3]=63' '.observed[0][4]="scratch"' '.observed[0][6]=false' \
              '.observed[0][7]="desc"' '.observed[0][8]=1' '.observed[0][8]=64' \
              '.observed[0][9]=2' '.observed[0][11]="limit"' '.observed[0][10]="bad"' \
              '.observed[0][4]="stack"|.observed[0][5]=8' '.observed[0][3]+=16' \
              '.observed|=map(select(.[0]!="payload::get_span"))' \
              '(.observed[]|select(.[10]=="firstEnd")|.[12])=0' \
              '(.observed[]|select(.[10]=="firstEnd")|.[13])=0' \
              '(.observed[]|select(.[10]=="firstEnd")|.[14])=1' \
              '(.observed[]|select(.[10]=="afterTag")|.[15])=0' \
              '(.observed[]|select(.[10]=="afterTag")|.[16])=1' \
              '(.observed[]|select(.[10]=="fieldStart")|.[17])=0' \
              '(.observed[]|select(.[10]=="fieldStart")|.[18])=1' \
              '(.observed[]|select(.[10]=="fieldStart")|.[19])=[]' \
              '(.observed[]|select(.[10]=="fieldStart")|.[11])="pos"'; do
    jq -c "$change" "$here/fixture.json" > "$temp/edit"
    reject "$temp/edit" "$temp/body"
done
head -c 3256 "$temp/body" > "$temp/edit"
reject "$here/fixture.json" "$temp/edit"

# The expected stream contains the original manifest and Lean projection
# for each changed word, or a single rejection line on a refused projection.
xxd -p -c4 "$temp/body" > "$temp/words"
i=0
while [ "$i" -lt 815 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$temp/words" | xxd -r -p > "$temp/edit"
    if "$bin" "$here/fixture.json" "$temp/edit" "$model" > "$temp/out" 2> "$temp/error"; then
        cat "$temp/out"
        echo
        if [ "$i" -eq 0 ]; then jq -jr '.[1]' "$temp/out" > "$temp/Changed.lean"; fi
    else
        test "$?" = 1
        test ! -s "$temp/out"
        grep -Fxq 'invalid linked reader domain' "$temp/error"
        echo reject
    fi
    i=$((i+1))
done > "$temp/projections"
test "$(digest "$temp/projections")" = 15f2c536a8402a651ea9d1d262892d8dcc34e66293d8f1817db3fda755f6e1dc
echo 'Matched 16 reader calls, three excluded fixture sites and 815 changed words'

if [ "${READER_DOMAIN_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    jq -jr '.[1]' original > ReaderDomains.lean
    lean -j1 -DwarningAsError=true -o ReaderDomains.olean ReaderDomains.lean
    LEAN_PATH="$temp" leanchecker ReaderDomains
    # The changed initial frame instruction must fail its actual Lean check.
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'error:' changed.log
    echo 'Lean accepted the original domains and rejected the changed frame'
fi
