#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir -p "$temp/$1"
    cp -R "$2/Kamotsu.toml" "$2/src" "$temp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$temp/$1" build >&2
}
if [ "$#" -lt 1 ]; then
    build tagged_read "$here"
    bin=$temp/tagged_read/target/debug/tagged_read
else
    bin=$1
fi
if [ "$#" -lt 2 ]; then
    build reader_calls "$here/../release/reader_calls"
    reader=$temp/reader_calls/target/debug/reader_calls
else
    reader=$2
fi
refuse() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/log" || test -s "$temp/rejected"; then
        echo "Unexpected tagged-reader acceptance: $*" >&2
        exit 1
    fi
    grep -qx 'invalid tagged reader packet' "$temp/log"
}
template=$here/../TaggedRead.lean.inc
source=$temp/TaggedRead.lean
"$bin" checked "$here/fixture.json" "$template" > "$source"
test "$(shasum -a 256 < "$source" | cut -d ' ' -f 1)" = \
    42db7a403befdfd3b705e8cab94c676293094522730ec6df6e0912d8a52bfa4e

# Generate actual release observations with the independent prefix interpreter.
fixture=$here/../release/reader_domains/fixture.json
xxd -r -p "$here/../release/reader_domains/fixture.hex" > "$temp/code"
prefix=$(jq -r '.routines[] | select(.[0]=="payload::get_prefix") | .[1]' "$fixture")
utf=$(jq -r '.routines[] | select(.[0]=="simdutf8::valid_utf8") | .[1]' "$fixture")
kind=8
for name in get_tagged read_option read_result; do
    jq -r --arg n "payload::$name" '.routines as $r | range(0; $r|length) as $i |
        select($r[$i][0]==$n) | [$r[$i][1], $r[$i-1][2], $r[$i][2]] | @tsv' "$fixture" > "$temp/info"
    read -r base begin stop < "$temp/info"
    printf '[%s,%s,%s,%s]' "$kind" "$base" "$prefix" "$utf" > "$temp/meta"
    dd if="$temp/code" of="$temp/body" bs=1 skip="$begin" count="$((stop-begin))" 2>/dev/null
    "$reader" rows "$temp/meta" "$temp/body" > "$temp/row"
    jq -ec --arg name "$name" '{($name):.[0]}' "$temp/row" > "$temp/$name"
    kind=$((kind+1))
done
jq -sc add "$temp/get_tagged" "$temp/read_option" "$temp/read_result" > "$temp/projected"
"$bin" project "$temp/projected" "$template" > "$temp/from-release"
cmp "$source" "$temp/from-release"
echo 'Matched checked and release tagged-reader tables for 12,792 cases.'

for edit in '.get_tagged.base+=4' '.read_option.target+=4' '.read_result.code+=[0]' \
        'del(.read_option)' '.get_tagged.name="read_result"' '.read_option.code[0]+=4294967296'; do
    jq -c "$edit" "$here/fixture.json" > "$temp/changed"
    refuse checked "$temp/changed" "$template"
done
for edit in 'del(.get_tagged[400])' '.read_option += [.read_option[-1]]' '.get_tagged[0][2]=0' \
        '.get_tagged[324][4]=2' '.read_result[161][5]=0' '.read_option[-1][6]=0' \
        '.read_result[0][0]=null' '.read_option[0]+=[0]' '.read_result[2][6]=8'; do
    jq -c "$edit" "$temp/projected" > "$temp/changed"
    refuse project "$temp/changed" "$template"
done
refuse control "$here/fixture.json"
refuse project "$here/fixture.json" "$template"
refuse checked "$temp/projected" "$template"
echo 'Rejected 18 malformed packets and mode changes.'

# Exercise the same four checked edits as the linked caller controls.
while read -r name offset mask; do
    jq -c --arg name "$name" --argjson i "$((offset/4))" --argjson bit "$mask" '
        {($name): (.[$name] | .code[$i] |=
            (if ((. / $bit | floor) % 2) == 0 then .+$bit else .-$bit end))}' \
        "$here/fixture.json" > "$temp/changed"
    refuse control "$temp/changed"
done <<'EDITS'
get_tagged 24 1
get_tagged 44 65536
read_result 124 65536
read_option 212 32
EDITS
for name in get_tagged read_option read_result; do
    jq -c --arg n "$name" '{($n):.[$n]}' "$here/fixture.json" > "$temp/body"
    "$bin" control "$temp/body" > "$temp/$name.rows"
done
jq -r '
    to_entries[] | .key as $name | .value as $fn | range(0; $fn.code|length) as $i |
    ($fn | .code[$i] |= (if .%2 == 0 then .+1 else .-1 end)) as $edited |
    "\($name) \($i) \({($name):$edited}|tojson)"' "$here/fixture.json" > "$temp/edits"
rejected=0
same=0
while read -r name index packet; do
    printf '%s' "$packet" > "$temp/changed"
    case "$name.$index" in
        get_tagged.26|get_tagged.33|get_tagged.69|get_tagged.70|get_tagged.71|read_option.50|read_result.45)
            "$bin" control "$temp/changed" > "$temp/observed"
            cmp "$temp/observed" "$temp/$name.rows"
            same=$((same + 1))
            ;;
        *)
            refuse control "$temp/changed"
            rejected=$((rejected + 1))
            ;;
    esac
done < "$temp/edits"
test "$rejected" = 214
test "$same" = 7
echo 'Matched 221 one-bit edits and rejected four additional caller controls.'

if [ "${TAGGED_READ_CHECK_LEAN:-0}" = 1 ]; then
    jq -c '.get_tagged[0][6]=7' "$temp/projected" > "$temp/changed"
    "$bin" project "$temp/changed" "$template" > "$temp/Changed.lean"
    cd "$here/../../lean"
    export LEAN_PATH="$temp"
    lean -j1 -DwarningAsError=true -R "$temp" -o "$temp/TaggedRead.olean" "$source"
    leanchecker TaggedRead
    if lean -j1 -DwarningAsError=true -R "$temp" "$temp/Changed.lean" > "$temp/log" 2>&1; then
        echo 'Accepted a wrong reader result' >&2
        exit 1
    fi
    grep -q 'error:' "$temp/log"
    echo 'Lean replayed the checked table and rejected a changed observation.'
fi
