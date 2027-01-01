#!/bin/sh
# Check branch token encodings, Lean bytes and projected controls.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/branch_readback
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

"$bin" witness "$fixtures/witness.json" >proof
test "$(digest proof)" = 5e8b16e81d3d1610de4098bb5b2625c25463f4bae7f7afc2df55d32ff12d3306
"$bin" routes "$fixtures/routes.json" >table
test "$(digest table)" = 5eab5234aa86fd2f8e20846291ec38435288b676fa8648cfceca3cb3e23bc9b9
sed 's/\[0,64,true\]/[0,64,1]/' "$fixtures/routes.json" >bad
reject 'unexpected route types' routes bad
printf 'end_block_exception_146578: ;' >fetch
test "$("$bin" labels "$fixtures/generated.json" fetch)" = \
    '[151892,151893,151891,151894,14548,311500,226346,226347,146578,0]'
cat fetch fetch >twice
reject 'missing exception label' labels "$fixtures/generated.json" twice
printf '["cleanup_03","cleanup_"]' >bad
reject 'unexpected label cleanup_03' suffix bad
printf '["old",[[],[]],[[],[]],[true,1,2,3,4,5,6,7,8,9],false]' >bad
reject 'bad labels' declare bad
printf '["end\\naxiom false"]' >bad
reject 'unsafe token' strings bad
printf 'if (a1 == _b) /* unreachable after return */' >conditional
test "$("$bin" c conditional)" = '["if","(","a1","==","_b",")"]'
reject 'unexpected branch comment' sail conditional
printf '/* another */' >bad
reject 'unexpected branch comment' c bad

# Exercise the three observation modes without the optional retained archive.
refused() { awk -v n="$1" 'BEGIN { for (i=0; i<n; i++) printf "%c", 1 }'; }
refused 35 >bits
printf '[true,3,["identical","lexical","renumbered"' >controls
for i in 1 2 3 4 5 6 7 8 9 10 11 12; do printf ',"other"' >>controls; done
printf '],[["zh"],["zg"],{"identical":1}],true,[".done (.lit .unit)"],0]' >>controls
"$bin" controls controls bits
sed 's/lexical/identical/' controls >bad
reject 'different branch reader observations' controls bad bits
refused 30 >bits
printf '[[1,23,69,295,73,575],["aliased dispatch","wrong lifetime","wrong lifetime","nonlocal dispatch"]]' >dispatch
"$bin" emission dispatch bits
sed 's/nonlocal dispatch/wrong lifetime/' dispatch >bad
reject 'unexpected dispatch storage verdict' emission bad bits
refused 60 >bits
printf '[56,426,426,[true,true,true,true,true,true,12,true,true,true,true,true,true]]' >summary
"$bin" retained summary bits proof proof
reject 'different branch evidence' retained summary bits proof table
sed 's/426,/425,/' summary >bad
reject 'different proof report coverage' retained bad bits proof proof
{ refused 59; printf '\000'; } >bad
reject 'unexpected evidence control verdict' retained summary bad proof proof

# Find the two regions in the Sail sources and in the generated C. The
# digests are of the answers of the retired Python host, plus a line end.
"$bin" source "$fixtures/sources.json" >found
printf '\n' >>found
test "$(digest found)" = 3f224ae9f27d84e59fb764bc1bf81ac0c0b598eb90857ee458c17d9098862b8e
"$bin" generated "$fixtures/hint.c" "$fixtures/fetch.c" >found
printf '\n' >>found
test "$(digest found)" = 17f18970cc68b90e1660c02ed2e58927cfdbdb947480985c927c738dcadc7aed
sed 's/function Hint_Branch/function Other_Hint/' "$fixtures/sources.json" >bad
reject 'expected one hint' source bad
sed 's/BranchType_RESET/BranchType_JMP/' "$fixtures/sources.json" >bad
reject 'expected one reset' source bad
sed 's/zBranchType_RESET);/zBranchType_JMP);/' "$fixtures/fetch.c" >bad
reject 'expected one guard' generated "$fixtures/hint.c" bad
sed 's/z__InstructionExecute(UNIT)/z__Execute(UNIT)/' "$fixtures/fetch.c" >bad
reject 'expected one continuation' generated "$fixtures/hint.c" bad
sed 's/end_block_exception_146578: ;//' "$fixtures/fetch.c" >bad
reject 'missing exception label' generated "$fixtures/hint.c" bad
head -8 "$fixtures/hint.c" >bad
reject 'unexpected hint size' generated bad "$fixtures/fetch.c"
finished=yes
