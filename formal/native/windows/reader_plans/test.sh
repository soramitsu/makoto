#!/bin/sh
# Portable archive and transcript controls. The Windows workflow separately
# runs Lean and leanchecker on the real PE and released escape Core.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$work/reader_plans
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
}
mkdir inputs
touch inputs/escape.exe inputs/escape.ofuda inputs/escape.json
"$bin" inputs inputs >/dev/null
refuse signed inputs
touch inputs/provenance.json
refuse inputs inputs
"$bin" signed inputs >/dev/null
ln -s inputs link
refuse signed link
mv inputs/escape.json verdict
ln -s ../verdict inputs/escape.json
refuse signed inputs
rm inputs/escape.json
mkdir inputs/escape.json
refuse signed inputs

for paths in '{}' '[false]' '[[],[true]]' '[[],["0"]]' '[[],[256]]' '[[],[-1]]' \
        '[[],[1],[1,2]]' '[[],[]]' '[[1]]' '[[],[1.0]]'; do
    printf '{"bound":2,"paths":%s}' "$paths" >bad
    refuse plan bad
done
printf '%s' '{"bound":0,"paths":[]}' >request
"$bin" plan request >leaf
jq -e '.parts=={} and (.proof|contains("leaf (by decide +kernel)"))' leaf >/dev/null
printf '%s' '{"bound":2,"paths":[[125],[]]}' >request
"$bin" plan request >reverse

# Generate the expected transcript independently, in numerical batch order.
jq -n 'def line: "\u0027"+.+"\u0027 depends on axioms: [propext, Classical.choice, Quot.sound]";
       {bound:2,log:[("projected"|line),"[[], [125]]"],
        batches:[range(65)|[("batch"+tostring|line)]],conclusion:[("translation"|line)]}' >log
test "$("$bin" verify log)" = 2
for edit in '.log[0]+="!"' '.log+=["extra"]' '.log[1]="[[125]]"' '.log[1]="[[],[]]"' \
    '.bound=1' 'del(.batches[0])' '.batches[2]=.batches[1]' '.batches|=reverse' \
    '.batches[64]+=["extra"]' '.conclusion=[]' '.conclusion[0]+="!"'; do
    jq "$edit" log >bad
    refuse verify bad
done
"$bin" discover log >plan
cmp plan reverse
jq -e '(.proof|split("branch (by decide +kernel)")|length)==3' plan >/dev/null
jq -e '(.parts|length)==65 and (.proof|contains("single (i := 125) node0"))' plan >/dev/null
mkdir lean
"$bin" model | jq -r '.[]' >names
while read -r name; do
    case "$name" in
        CoreJson) cp "$here/../../../lean/audit/NativeProof/CoreJson.lean" lean/ ;;
        *) cp "$here/../$name.lean" lean/ ;;
    esac
done <names
cp "$here/../../../lean/lean-toolchain" lean/
cp "$here/ReaderControls.lean.in" lean/ReaderControls.lean
printf '%s\n' '-- input' >declaration
cp declaration lean/ReaderInput.lean
jq -jr '.proof' plan >lean/ReaderProof.lean
i=0
while [ "$i" -lt 65 ]; do
    jq -jr --arg n "batch$i" '.parts[$n]' plan >"lean/Batch$i.lean"
    i=$((i+1))
done
touch lean/Reader.olean
printf core >core
printf image >image
digest() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d' ' -f1; }
jq -n --arg c "sha256:$(digest core core)" --arg a "sha256:$(digest artifact image)" \
    '{core:$c,toolchain:"compiler",verdict:{ofuda:"proof",artifact:$a}}' >release
jq -n '{obligations:[range(5)|{id:tostring,goal:("goal"+tostring)}]}' >ofuda
"$bin" entry release ofuda >entry.json
jq -e '.goals[4]==["4","goal4"] and .reviewed==false' entry.json >/dev/null
jq 'del(.obligations[2])' ofuda >short
refuse entry release short
jq '{entry:.,arch:"x86_64",origin:{unsigned:true},toolchain:"compiler"}' entry.json >request
"$bin" regression request core >/dev/null
refuse regression request image
set -- request core image declaration "$here/.."
"$bin" publish "$@" lean out >digest
test "$(cat digest)" = "$(shasum -a 256 out/results.json | cut -d' ' -f1)"
test ! -e out/Reader.olean
test "$(find out -type f | wc -l)" -eq 86
jq -e '(.source_sha256|length)==83 and .bound==2 and .theorem=="translation"' out/results.json >/dev/null
"$bin" check "$@" out | cmp - digest
refuse publish "$@" lean out
for edit in '.toolchain="other"' '.origin={producer:"other"}'; do
    jq "$edit" request >changed
    refuse check changed core image declaration "$here/.." out
done
cp lean/ReaderProof.lean prior
printf x >>lean/ReaderProof.lean
refuse publish "$@" lean unchecked
test ! -e unchecked
mv prior lean/ReaderProof.lean
printf x >>lean/Batch0.lean
refuse publish "$@" lean unchecked
test ! -e unchecked
for file in Reader.lean Batch64.lean ReaderControls.lean ReaderInput.lean ReaderProof.lean core.json results.json lean-toolchain; do
    cp "out/$file" prior
    printf x >>"out/$file"
    refuse check "$@" out
    mv prior "out/$file"
done
mv out/Batch0.lean out/Extra.lean
refuse check "$@" out
mv out/Extra.lean out/Batch0.lean
touch out/extra
refuse check "$@" out
echo 'Checked producer inventories, 65 reader batches, transcript edits and the 86-file archive.'
