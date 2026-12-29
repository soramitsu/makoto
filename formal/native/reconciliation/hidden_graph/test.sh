#!/bin/sh
# Sail dependency closure, guard masks and Lean output on synthetic inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/hidden_graph
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
gzip -dc "$fixtures/registers.json.gz" >registers
"$bin" registers registers >out
test "$(digest out)" = f81a73916942c9e66981c218723a3aba2a690b91bcdfad2db39b4db7c0a0558d
echo '[7,["0x1234","0xabcd"],["0x0"],["0x0","0x7"]]' >graph
"$bin" graph graph >out
test "$(digest out)" = a40793a0dfa1f411d60d38c07726f3b37a00c45cf4929d372e83dcdf154bfbda
sed 's/0x1234/bad/' graph >changed
reject 'invalid graph chunk' graph changed
edit() {
    sed "$1" "$source" >changed
    reject "$2" "$task" changed
}
source=registers task=registers
edit 's/"x0000",//' 'wrong register list'
edit 's/"x0001"/"x0000"/' 'wrong register list'
edit 's/\[0,0\],\[4,1\]/[4,1],[0,0]/' 'wrong sites'
edit 's/\[4,1\]/[3,1]/' 'wrong sites'
edit 's/\[4,1\]/[4,4294967296]/' 'wrong sites'
edit 's/,\[0\],\[1,2,3/,[],[1,2,3/' 'incomplete register partition'
edit 's/,\[0,1\],\[2,3/,[],[0,1,2,3/' 'inconsistent register sets'

test "$("$bin" broad "$fixtures/isa.json")" = '[[0,1,2,3,4],[0,1,2,3,4]]'
test "$("$bin" narrow "$fixtures/isa.json")" = '[[1,4],[1,4]]'
test "$("$bin" broad "$fixtures/cycle.json")" = '[[0,1,2,3,4,5,6],[0,1,2]]'
test "$("$bin" narrow "$fixtures/cycle.json")" = '[[0,1,2,4,6],[0,1]]'
test "$("$bin" narrow "$fixtures/extra.json")" = '[[0,1,2,4,6],[0,1,2]]'
test "$("$bin" narrow "$fixtures/cross.json")" = '[[0,1,2,3,4,5,6],[0,1,2]]'
test "$("$bin" inventory "$fixtures/inventory.json")" = "$(cat "$fixtures/packed.json")"
source=$fixtures/inventory.json task=inventory
edit 's/\[0,1,2,4,6\]/[0,1,2,4,6,7]/' 'incorrect reachability partition'
echo '[[1,65535,2],16,2]' >chunks
test "$("$bin" chunks chunks)" = '["0xffff0001","0x2"]'
for bad in 0 -1 65536; do
    echo "[[$bad],16,1]" >chunks
    reject 'invalid packed identifier' chunks chunks
done

source=$fixtures/guards.json task=guards
test "$("$bin" guards "$source")" = '[[4026531843,2952790019],[4294967295,3573563487]]'
edit 's/\[4,4,0,0,0\]/[9,"} else {  zb = true;  }"]/' 'unrecognized C decoder condition } else {  zb = true;  }'
edit 's/1,1,0,4,28/1,1,0,5,28/' 'wrong C opcode slice'
edit 's/2,2,1,11,0/2,2,1,16,0/' 'invalid decoder literal'
edit 's/1,3,0,2,0/1,3,0,2,29/' 'overlapping comparisons'
edit 's/1,1,0,4,28/1,1,2,4,28/' 'wrong C opcode slice'
edit 's/7,6,0,0,0/3,6,0,0,0/' 'missing decoder condition'
echo '[[661,2,[[2,1,0,7,0],[3,1,0,0,0],[8,0,0,0,0]]]]' >label
test "$("$bin" guards label)" = '[[4294967295,7]]'
sed 's/661/660/' label >changed
reject 'unrecognized extra guard' guards changed
echo '["wrong model snapshot","missing Sail register","incomplete function index",["V"],["A","O"],["O"]]' >observations
test "$("$bin" observations observations)" = 6
sed 's/"A",//g' observations >changed
reject 'unexpected C observations' observations changed

# Synthetic packets exercise every gate through the final caller digest.
# Only the separately retained model can supply a positive caller response.
test "$("$bin" plan)" = '[[0,1],[2,1],[0,1024],[1,1024]]'
patch() {
    printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
dd if=/dev/zero of=opening bs=800 count=1 2>/dev/null
patch opening 0 'LIAS'
patch opening 8 '\0001'
patch opening 16 '\0050\0166\0027\0000\0001'
patch opening 272 '\0260\0365\0377\0017\0003'
cp opening step
patch step 16 '\0054'
patch step 272 '\0220'
cp opening complete
patch complete 8 '\0140'
patch complete 16 '\0320\0211\0033\0000\0001'
reject 'wrong first caller state' trials opening step opening complete complete
reject 'caller changed with TPIDR_EL0' trials opening step opening complete opening
reject 'halted state advanced' trials opening step step complete complete
reject 'expected SUB SP, SP, #32' trials opening opening opening complete complete
reject 'wrong opening state' trials step step opening complete complete
