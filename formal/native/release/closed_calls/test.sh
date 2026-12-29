#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/closed_calls
else
    bin=$1
fi
doc=$here/fixture.json
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
xxd -r -p "$here/fixture.hex" > "$temp/code"
"$bin" "$doc" "$temp/code" > "$temp/original"
test "$(digest "$temp/original")" = ee51c3e6c2c508e6a0fd1afb1efbeed0e3e0766fc13e6555098b298d2b822e6a
jq -e '.[0] | (.sites|length)==37 and (.fixtures|length)==13 and
    (.unvisited_internal_calls|length)==1' "$temp/original" > /dev/null

for change in '.controls=1' '.fixtures[0][4]="Nat"' '.fixtures[0][5]=["io"]' \
              '.fixtures[0][6]=["x"]' '.fixtures[0][7]=[true]' \
              '.fixtures[0][8]=0' '.fixtures[0][9]=1' \
              '.fixtures[0][13][0][0]+=1' '.fixtures[0][13][0][1]+=4' \
              '.selected[0]=.selected[1]' '.fixtures|=.[1:]'; do
    jq -c "$change" "$doc" > "$temp/edit"
    if "$bin" "$temp/edit" "$temp/code" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo "Accepted changed closed call evidence $change" >&2
        exit 1
    fi
    grep -Fxq 'invalid linked fixture domain' "$temp/error"
done

# Keep the symbolic trace fixed and toggle the low bit of each instruction.
# One unvisited BL changes the inventory, without generating a new theorem.
xxd -p -c4 "$temp/code" > "$temp/words"
i=0
while [ "$i" -lt 881 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$temp/words" | xxd -r -p > "$temp/edit"
    if "$bin" "$doc" "$temp/edit" > "$temp/out" 2> "$temp/error"; then
        cat "$temp/out"
        echo
    else
        test "$?" = 1
        test ! -s "$temp/out"
        grep -Fxq 'invalid linked fixture domain' "$temp/error"
        echo reject
    fi
    i=$((i+1))
done > "$temp/projections"
test "$(digest "$temp/projections")" = 0ba27177c8ec8b5a7038d22f46e6ebccf07d72c91293d740819a47880de63539
echo 'Matched 13 closed fixtures, 37 observed calls, one unvisited call and 881 edited words'

if [ "${CLOSED_CALL_CHECK_LEAN:-0}" = 1 ]; then
    jq -c '.fixtures[0][10]="false"' "$doc" > "$temp/edit"
    "$bin" "$temp/edit" "$temp/code" > "$temp/changed"
    cd "$temp"
    jq -jr '.[1]' original > FixtureDomains.lean
    lean -j1 -DwarningAsError=true -o FixtureDomains.olean FixtureDomains.lean
    LEAN_PATH="$temp" leanchecker FixtureDomains
    jq -jr '.[1]' changed > Changed.lean
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'error:' changed.log
    echo 'Lean accepted the original fixture goals and rejected the false claim'
fi
