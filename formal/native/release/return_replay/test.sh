#!/bin/sh
# Exercise the controller without requiring a signed image or a Lean build.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-replay.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    check=$tmp/target/debug/return_replay
elif [ "$#" = 1 ]; then
    check=$1
else
    echo 'usage: test.sh [CHECKER]' >&2
    exit 2
fi
case "$check" in /*) ;; *) check=$PWD/$check ;; esac
cd "$tmp"
reject() {
    if "$check" "$@" > partial 2> error || [ -s partial ]; then
        echo "accepted or emitted partial output for changed $1 input" >&2
        exit 1
    fi
    grep -q '^invalid return proof input$' error
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }

# Code for two routines in one section, with a four-byte gap.
printf 'head12345678xxxxabcd' > image
echo '{"text":0,"sections":[["T","t",64,16,4,0]],"functions":[[64,4,8],[76,16,4]]}' > index
echo '{"imports":[[128,"_exit"],[136,"_free"],[144,"___stack_chk_fail"]],"probes":[68]}' > linkage
"$check" layout index linkage image > layout.json
jq -e '. == {base:64,file:4,batches:null,imports:[128,136,144],probes:[68],functions:[[64,8],[76,4]]}' layout.json >/dev/null
"$check" depths index linkage image > packet
head -n 1 packet | jq -e '.fatal == [128,144]' >/dev/null
sed -n '2p;2q' packet | jq -e '.starts == [64,76] and .parts[1] == {start:76,size:4}' >/dev/null
[ "$(tail -n +3 packet)" = 12345678abcd ]
for edit in '.functions=[]' '.functions[0][2]=3' '.functions[1][1]=17'; do
    jq "$edit" index > bad
    reject depths bad linkage image
done
echo '[[[0,64],[]],[[4294967295],[]]]' > marks
printf '\000\000\000\000\100\000\000\000\377\377\377\377' > expected
"$check" pack layout.json marks > actual
cmp expected actual
for edit in '[]' '.[1][0]=[]' '.[1][0][0]=-1' '.[1][0][0]=4294967296'; do
    jq "$edit" marks > bad
    reject pack layout.json bad
done

# Sort imported modules by name (10 precedes 2). Enforce an exact cover.
mkdir modules
echo 'def f1 : Routine := value' > modules/LinkRoutines2.lean
reject batches layout.json modules
echo 'def f0 : Routine := value' > modules/LinkRoutines10.lean
"$check" batches layout.json modules > jobs.json
jq -se '.[0].batches == [10,2] and .[1] == [{batch:10,ids:[0]},{batch:2,ids:[1]}]' jobs.json >/dev/null
for id in 0 2; do
    echo "def f$id : Routine := value" > modules/LinkRoutines3.lean
    reject batches layout.json modules
done

# Frame and pair receipts must agree on the received bytes and model.
im=$(digest image)
echo "{\"image_sha256\":\"$im\",\"routines\":[{\"start\":64},{\"start\":76}]}" > register
reg=$(digest register)
echo "{\"image_sha256\":\"$im\",\"register_proof\":\"$reg\"}" > frame
echo "{\"image_sha256\":\"$im\"}" > pair
printf 'model\n\n' > pair-guard
echo model > live-guard
[ "$("$check" physical .)" = 2 ]
printf 'model\r\n' > live-guard
reject physical .
echo model > live-guard
echo ' ' >> register
reject physical .
sed '$d' register > clean
mv clean register
[ "$("$check" physical .)" = 2 ]
echo changed >> image
reject physical .

# Only exact, named return dependencies can feed the ABI proof.
mkdir -p progress/Z progress/A
cp register progress/A/link-register.json
cp register progress/Z/link-register.json
echo "{\"image_sha256\":\"$im\",\"inputs\":{\"link-register.json\":\"$reg\",\"link-pairs.json\":\"$(digest pair)\",\"call-frames.json\":\"$(digest frame)\"}}" > physical
[ "$("$check" select progress link-register.json physical)" = progress/A ]
reject select progress failed.json physical
reject select progress call-frames.json physical
echo '{}' > coverage
"$check" loans . | jq -e '.starts == [64,76]' >/dev/null
echo changed >> register
reject loans .

# Preserve the exact, sorted report including the final newline.
echo '{"probes":2}' > facts
"$check" receipt probes . modules > result
jq -nS --arg hash "$(digest image)" '{domain:"valid private stack, fixed guard prologue and Darwin returning probe ABI",image_sha256:$hash,probes:2}' > expected
tail -n +2 result > actual
cmp expected actual
reject receipt missing . modules
reject layout index linkage image extra
echo 'Linked return observations, register batches, proof dependencies and report bytes checked.'
