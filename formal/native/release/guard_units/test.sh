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

# Three reached stores and the writable result of one SHA-224 call.
sha_guard() {
    "$bin" sha "$1" "$2" "$here/Closed.lean.inc" "$here/Closed.json.in" \
        "$here/ClosedMutation.lean.inc" "$here/ClosedMutation.json.in"
}
reject_sha() {
    rc=0
    sha_guard "$@" > "$temp/out" 2> "$temp/error" || rc=$?
    test "$rc" = 1
    test ! -s "$temp/out"
    grep -Fxq 'invalid closed fixture guard evidence' "$temp/error"
}
xxd -r -p "$here/sha224.hex" > "$temp/sha224"
sha_guard "$here/sha224.json" "$temp/sha224" > "$temp/sha"
jq -e '(.[0]|contains("theorem preserves17") and contains("callTarget 4980")) and
       (.[1].caller_stores|length)==3 and .[1].calls[0].writable[0].offset_from_entry_sp== -52 and
       .[2][0].pc==4972 and .[2][0].guard== -24 and (.[2][1]|contains("theorem overlappingResult"))' \
       "$temp/sha" > /dev/null
for change in '.dynamic=2' '.seen+=[27]' 'del(.stores[1])' '.calls=[]' \
              '.calls[0][1]+=4' '.calls[0][3][0][0][1]+=8' '.stores[0][1][0][2][0][0]= -24'; do
    jq "$change" "$here/sha224.json" > "$temp/edit"
    reject_sha "$temp/edit" "$temp/sha224"
done
# Remove both X8 address computations. The control must have a unique
# last applicable assignment before the recorded call.
sed -e 's/e8730091/1f2003d5/' -e 's/e8670091/1f2003d5/' "$here/sha224.hex" | xxd -r -p > "$temp/edit"
reject_sha "$here/sha224.json" "$temp/edit"
echo 'Checked SHA-224 argument and store ranges and eight refusals'

# The malformed-frame fixture includes paired stores, writable frame
# buffers, private CRC stacks and an indirect Header return through X8.
frame_guard() {
    "$bin" frame "$1" "$2" "$here/Frame.lean.inc" "$here/Frame.json.in" \
        "$here/FrameMutation.lean.inc" "$here/FrameMutation.json.in"
}
reject_frame() {
    rc=0
    frame_guard "$@" > "$temp/out" 2> "$temp/error" || rc=$?
    test "$rc" = 1
    test ! -s "$temp/out"
    grep -Fxq 'invalid closed fixture guard evidence' "$temp/error"
}
xxd -r -p "$here/frame.hex" > "$temp/frame-code"
frame_guard "$here/frame.json" "$temp/frame-code" > "$temp/frame"
jq -e '(.[0]|contains("theorem called81_17")) and (.[1].body_write_ranges|length)==103 and
       (.[1].calls|length)==18 and .[1].canary_below_entry_sp==88 and
       .[2][0].pc==23716 and .[2][0].mutated==3506512808 and (.[2][1]|contains("theorem genuineOverlap"))' \
       "$temp/frame" > /dev/null
for change in '.saved=false' '.seen+=[442]' '.seen-=[433]' '.site.allocation=512' \
              '.footprints[0].below_sp=88' 'del(.footprints[1])' '.footprints[2].size=2' \
              '.calls[0].target+=4' '.calls[1].writable[1]-=1' '.calls[2].writable=[-736,0]'; do
    jq "$change" "$here/frame.json" > "$temp/edit"
    reject_frame "$temp/edit" "$temp/frame-code"
done
sed 's/a84303d1/1f2003d5/' "$here/frame.hex" | xxd -r -p > "$temp/edit"
reject_frame "$here/frame.json" "$temp/edit"
echo 'Checked frame fixture loans, the Header return address and eleven refusals'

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
    {
        printf 'import Lean\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
        for name in guard_indirect guard_indirect_unit guard_indirect_sha_fixtures; do
            cat "$here/../$name.lean.inc"
            echo
        done
        echo 'open Norito.Release.GuardWrites Norito.Release.UnitGuards Norito.Release.ShaFixtureGuards'
        jq -jr '.[0],.[2][1]' sha
    } > ClosedSha.lean
    lean -j1 -DwarningAsError=true -o ClosedSha.olean ClosedSha.lean
    LEAN_PATH="$temp" leanchecker ClosedSha
    echo 'Lean checked the closed SHA-224 fixture and its changed output address'
    {
        printf 'import Lean\nset_option maxRecDepth 16384\n'
        cat "$here/../guard_indirect.lean.inc"
        echo 'open Norito.Release.GuardWrites'
        jq -jr '.[0],.[2][1]' frame
    } > ClosedFrame.lean
    lean -j1 -DwarningAsError=true -o ClosedFrame.olean ClosedFrame.lean
    LEAN_PATH="$temp" leanchecker ClosedFrame
    echo 'Lean checked the frame write ranges and the overlapping Header return buffer'
fi
