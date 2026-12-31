#!/bin/sh
# Exercise the receipt protocol with small synthetic observations. No Lean proofs are compiled here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/array-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/array_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked array evidence' err
}
invalid() {
    if sh "$here/../array_read_progress.sh" "$@" >partial 2>err; then
        echo "accepted invalid arguments $*" >&2
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
}
invalid
invalid --image IMAGE --out DIR
invalid --write --encoder PAYLOAD --image IMAGE --core CORE --out DIR
invalid --slots --write --image IMAGE --core CORE --out DIR
invalid --slots --containers --image IMAGE --core CORE --out DIR
invalid --unknown --image IMAGE --core CORE --out DIR
mkdir out
echo '{"fns":[{"name":{"name":"read_array","module":"payload"}},
              {"name":{"name":"write_array","module":"payload"}},
              {"name":{"name":"write_array","module":"encoder"}}],"consts":[]}' >core
"$entries" ordered >ordered
jq -Scj . core >expected
cmp ordered expected
echo '[[0,4,0,4],[1,8,4,168],[2,176,172,4]]' >ranges
# A store through x0, then a writer with a stack store that must be
# excluded and a reached indirect store in the second word.
printf '000000f9e00300f9000000f9' | xxd -r -p >image
dd if=/dev/zero bs=1 count=164 2>/dev/null >>image
echo '{"payload::read_array":0,"payload::write_array":1,"encoder::write_array":2}' >ids
echo '[[1],[0,0,4]]' >write-plan
echo '[[2],[0]]' >read-plan
echo '[[0],[3]]' >encoder-plan
"$entries" container-call | jq -e '. == {base:176,code:[0],module:"encoder",name:"write_array",target:8}' >/dev/null
"$entries" containers | jq -e '. == {read:[2],write:[1],encoder:[3]}' >/dev/null
"$entries" counts | jq -e '. == {"payload::read_array":1,"payload::write_array":2,"encoder::write_array":1}' >/dev/null
echo '[[],[3]]' >encoder-plan
reject containers
echo '[[0],[3]]' >encoder-plan
echo '[[2],[4]]' >read-plan
reject counts
echo '[[2],[0]]' >read-plan
echo '[[1],[1]]' >write-plan
reject containers
echo '{"payload::read_array":0,"payload::write_array":2,"encoder::write_array":1}' >ids
reject container-call
printf '%064d' 1 >binding
echo '[0,null,"reader",[]]' >selection
printf reader >kind
echo '[[[0,1,2]],[8,4,4]]' >plan
"$entries" metadata >observed
jq -e '.pc==4 and .seen==[4,8] and .lanes==[[0,1,2]] and .core_routine_sha256=="reader"' observed >/dev/null
"$entries" body >bytes
[ "$(xxd -p bytes)" = 000000f9 ]
echo '[1,null,"writer",[]]' >selection
printf writer >kind
"$entries" metadata >observed
jq -e '.pc==8 and .seen==null and .lanes==[[0,1,2]]' observed >/dev/null
echo '[2,1,"caller",[]]' >selection
printf encoder >kind
"$entries" metadata >observed
jq -e '.pc==176 and .target==8 and .lanes==null' observed >/dev/null
"$entries" callee >bytes
"$entries" writer >expected
cmp bytes expected
cp ranges valid
for change in 'del(.[2])' '.[2][1]=177' '.[2][2]=173' '.[2][3]=8' '.[2][3]=3' '.[0][0]=2'; do
    jq "$change" valid >ranges
    reject body
done
mv valid ranges
echo changed >binding
reject metadata

printf slots >kind
echo '{"proof_sha256":"reader"}' >out/array-read-progress.json
echo '{"proof_sha256":"writer"}' >out/array-write-progress.json
"$entries" mutation >bad
[ "$(xxd -p -s 164 -l 4 bad)" = 00000800 ]
"$entries" slots >input
jq -e '.changed==524288 and .reader.static==[0] and .writer.static==[1]
       and .reader.progress.proof_sha256=="reader" and .writer.progress.proof_sha256=="writer"' input >/dev/null
echo >>bad
reject slots
jq '.[1][3]=164' ranges >changed
mv changed ranges
reject mutation

printf reader >kind
echo '["generated",{"theorem":"Reader.finishes"}]' >packet
printf generated >out/ArrayReadProgress.lean
printf compiled >out/ArrayReadProgress.olean
"$entries" receipt >receipt
[ "$(head -n1 receipt)" = Reader.finishes ]
sed '1d' receipt >report
jq -e '(.proof_sha256|length)==64 and (.olean_sha256|length)==64' report >/dev/null
echo >>out/ArrayReadProgress.lean
reject receipt
printf slots >kind
printf generated >out/ArrayStoreWindows.lean
printf compiled >out/ArrayStoreWindows.olean
jq -n --slurpfile report report '["generated",{proof_sha256:$report[0].proof_sha256,entries:{}}]' >packet
"$entries" receipt >receipt
[ "$(head -n1 receipt)" = '{}' ]
echo '["generated",{"proof_sha256":"wrong","entries":{}}]' >packet
reject receipt
echo 'Checked array selectors, register mutation, indirect stores and compiled-source receipts'
