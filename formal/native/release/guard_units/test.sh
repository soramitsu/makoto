#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/guard_units
else
    bin=$1
fi
project() {
    "$bin" "$1" "$2" "$here/../guard_indirect.lean.inc" "$here/../guard_indirect_unit.lean.inc"
}
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
doc=$here/fixture.json
xxd -r -p "$here/fixture.hex" > "$temp/code"
project "$doc" "$temp/code" > "$temp/original"
test "$(digest "$temp/original")" = d10ce071f55ec4edd4d16d78a666cf685f71119bd32543df0dd2e761c42e007e
jq -e '(.[0].entries|length)==8 and ([.[0].entries[].reachable_stores[]]|length)==122 and
       ([.[0].entries[].reachable_calls[]]|length)==31 and
       ([.[0].entries[].reachable_calls[].writable[]]|length)==24' "$temp/original" > /dev/null

# Saved address, stack base, fetch ancestry, branch, call and loan evidence.
for change in '.[0][10][7][3]=136' '.[0][10][7][2]=0' '.[0][10][7][3]=null' \
              '.[0][10][8][0]=2' '.[0][10][8][1]=0' '.[0][11][0][3][0][0]=1' \
              '.[0][11][0][3][0][1]=16' '.[0][9]=.[0][8]' \
              '.[3][11][0][4][0][1]=232' '.[3][11][0][4][0][1]=276' \
              '.[3][13][4]+=8' '.[0][10][9][3]=null'; do
    jq -c "$change" "$doc" > "$temp/edit"
    if project "$temp/edit" "$temp/code" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo "Accepted changed guard evidence $change" >&2
        exit 1
    fi
    grep -Fxq 'invalid closed fixture guard evidence' "$temp/error"
done

# Keep the observed fetch histories fixed and change each linked word.
xxd -p -c4 "$temp/code" > "$temp/words"
i=0
while [ "$i" -lt 738 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$temp/words" | xxd -r -p > "$temp/edit"
    if project "$doc" "$temp/edit" > "$temp/out" 2> "$temp/error"; then
        cat "$temp/out"
        echo
    else
        test "$?" = 1
        test ! -s "$temp/out"
        grep -Fxq 'invalid closed fixture guard evidence' "$temp/error"
        echo reject
    fi
    i=$((i+1))
done > "$temp/projections"
test "$(digest "$temp/projections")" = 5fbefb1cc56b12d3273b38a161ae3c0b9c6276dcb8792b01d19e15778923c981
echo 'Matched eight fixtures, 122 stores, 31 calls, 24 writable loans and 738 edited words'

if [ "${UNIT_GUARD_CHECK_LEAN:-0}" = 1 ]; then
    jq -c '.[0][12] |= sub("true = true"; "false = true")' "$doc" > "$temp/edit"
    project "$temp/edit" "$temp/code" > "$temp/changed"
    cd "$temp"
    jq -jr '.[1]' original > UnitGuardWrites.lean
    lean -j1 -DwarningAsError=true -o UnitGuardWrites.olean UnitGuardWrites.lean
    LEAN_PATH="$temp" leanchecker UnitGuardWrites
    jq -jr '.[1]' changed > Changed.lean
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'error:' changed.log
    echo 'Lean accepted the original guard proof and rejected the false path claim'
fi
