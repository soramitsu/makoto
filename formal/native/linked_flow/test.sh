#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/linked_flow
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > rejected 2> error; then
        echo "accepted $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s rejected
    grep -qx 'invalid linked stack annotation' error
}
echo '{"start":41700,"starts":[41700],"imports":[[47212,"_memcpy"],[47224,"_memmove"]],"probes":[]}' > meta
xxd -r -p "$here/../release/copy_paths/fixture/text.hex" > code
"$bin" one meta code > good
jq -e '.[0] == [range(55) | if . == 0 or . == 49 or . == 54 then 0 else 16 end] and
    .[1]=={"conditional_branches":8,"direct_calls":2,"returns":2}' good >/dev/null
jq '.imports=[]' meta > stale
reject one stale code
sed '2s/^fd030091$/c0035fd6/' "$here/../release/copy_paths/fixture/text.hex" | xxd -r -p > bad
reject one meta bad
jq '.parts=[{start:.start,size:220},{start:.start,size:220}]' meta > combined
cat code bad > bodies
"$bin" batch combined bodies > result
jq -e --slurpfile good good '.==[$good[0],null]' result >/dev/null
reject batch combined code

echo '{"start":100,"starts":[100,104],"imports":[[104,"_exit"]],"probes":[100]}' > local
one() {
    echo "$1" | xxd -r -p > word
    "$bin" one local word > observed
    test "$(cat observed)" = "$2"
}
one 01000094 '[[0],{"direct_calls":1}]'
one 01000014 '[[0],{"tail_calls":1}]'
one 00023fd6c0035fd6 '[[0,0],{"stack_probe_calls":1,"returns":1}]'
one c0035fd600000000 '[[0,null],{"returns":1}]'
for hex in 00001fd6 ff4300d1c0035fd6 ff430091c0035fd6 40000054ff4300d1c0035fd6 02000094c0035fd6; do
    echo "$hex" | xxd -r -p > word
    reject one local word
done
jq '.probes=[108]' local > probe
echo 01000014 | xxd -r -p > word
reject one probe word
echo 'Checked linked stack depths, calls, probe sites, dead words and nine invalid inputs.'

# Three linked routines in a compact byte fixture. A direct call carries
# 16 live bytes, the middle routine tail-calls a 48-byte leaf, and an
# external memcpy stub makes no contribution to the internal budget.
printf '__TEXT\000\000\000\000\000\000\000\000\000\000' > image
echo fd7bbfa90400009409000094fd7bc1a8c0035fd6ff8300d1ff83009101000014ffc300d1ffc30091c0035fd6 | xxd -r -p >> image
printf '_memcpy' >> image
cat > index <<'EOF'
{"segments":[[0,0,67,0,67,5,5]],"sections":[[0,0,1216,44,16,1]],"text":0,
 "functions":[[1216,16,20],[1236,36,12],[1248,48,12]],"patches":[[2048,60,67,1,0]]}
EOF
echo '{"imports":[[1260,"_memcpy"]],"probes":[]}' > linkage
"$bin" emit index linkage image > base
"$bin" mutations index linkage image | cmp - base
"$bin" branches index linkage image > branch-view
jq -e '.bindings==[[2048,"_memcpy",1,0]] and .depths==[[1244,0]]' branch-view >/dev/null
jq -e '.depths==[]' base >/dev/null
mkdir build
"$bin" lift index linkage image build > packet
head -n 1 packet | jq -e '.=={"routines":3,"words":11,"jobs":[["FlowCandidate0",11]]}' >/dev/null
tail -n +2 packet | jq -e '([.routines[].max_internal_stack_bytes] == [64,48,48]) and
    ([.routines[].max_nested_internal_calls] == [2,1,0]) and
    (.counts=={"direct_calls":2,"returns":2,"tail_calls":1})' >/dev/null
hash=$(shasum -a 256 < build/FlowCandidate0.lean | cut -d ' ' -f 1)
test "$hash" = 160f57bf0867870bc341d1fe958d9ec12354b0c3b9c170fff636226b4802f220
# Refuse overwriting an existing module even if the source is identical.
reject lift index linkage image build
mkdir changed
for edit in '.probes=[1220]' '.imports=[]'; do
    jq -c "$edit" linkage > changed-links
    reject lift index changed-links image changed
done
for edit in '.functions[1][1]=67' '.functions[0][2]=22' '.functions[1][0]=1216'; do
    jq -c "$edit" index > changed-index
    reject lift changed-index linkage image changed
done
# BL _root yields an internal call cycle. RET in the first word leaves
# unreachable instructions, which a complete Flow proof cannot omit.
for edit in '20 ffffff97' '16 c0035fd6'; do
    cp image changed-image
    echo "${edit#* }" | xxd -r -p | dd of=changed-image bs=1 seek="${edit%% *}" conv=notrunc 2>/dev/null
    reject lift index linkage changed-image changed
done
echo 'Matched nested budgets, ranks, views and proof source. Rejected eight image and output changes.'
if [ "${FLOW_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$tmp/build"
    cd "$here/../../lean"
    lean -DwarningAsError=true -R "$here/.." -o "$LEAN_PATH/Flow.olean" "$here/../Flow.lean"
    lean -j1 -M4096 -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/FlowCandidate0.olean" "$LEAN_PATH/FlowCandidate0.lean"
    leanchecker FlowCandidate0
    echo 'Replayed all 11 instructions in the three-routine fixture.'
fi
