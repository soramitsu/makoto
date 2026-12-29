#!/bin/sh
# Check entry bytes, stale ranks, retained LRAT identities and receipt shape.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/header-receipts.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
case "$#" in
    0)
        cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
        "${KAMOTSU:-kamotsu}" --package "$tmp" build
        exe=$tmp/target/debug/header_receipts ;;
    1) exe=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo 'usage: test.sh [header_receipts]' >&2; exit 2 ;;
esac
cd "$tmp"
reject() {
    status=0
    "$exe" "$@" > partial 2> diagnostic || status=$?
    test "$status" -eq 1 && test ! -s partial && test -s diagnostic
}
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }

printf 'linked' > image
printf 'def rank := 3\n' > proof
printf '{"fns":[]}' > core
printf '1 0 0\n' > lrat
printf 'p cnf 1 1\n1 0\n' > cnf
jq -nc --arg image "$(sha image)" --arg source "$(sha proof)" \
    '{image_sha256:$image,transitive:{source_sha256:$source,entry_bounds:{"frame::read_word":3}}}' >bounds
"$exe" ranks image bounds proof | jq -e '.ranks["frame::read_word"]==3' >/dev/null
reject ranks core bounds proof
reject ranks image bounds cnf
reject ranks image bounds proof extra
echo '{"raw_digest":"8f5ca0a4cc74bd17ce9dabc3b9a0bdda014726fbcc1a3dcb47ac20675f4c81a9","entries":{"frame::read_word":{"base":8,"code":[305419896,4294967295]}}}' > selected
"$exe" body selected read_word > bytes
printf '\170\126\064\022\377\377\377\377' > expected
cmp expected bytes
reject body selected write_word
for mutation in '.base=3' '.code=[]' '.code=[4294967296]'; do
    jq ".entries[\"frame::read_word\"]|=($mutation)" selected > edited
    reject body edited read_word
done

echo '{"instructions":17}' > inventory
echo '{"guards":3,"control":{"returned_tags":[1,0]}}' > observed
"$exe" result image core inventory selected observed proof lrat > record
jq -e --arg hash "$(sha lrat)" '.lrat_sha256==$hash and .instructions==17 and
    .symbolic_paths==3 and .writable_result_size==32' record >/dev/null
jq '.raw_digest="bad"' selected > edited
reject result image core inventory edited observed proof lrat
"$exe" streaming image core inventory selected observed proof proof cnf lrat > record
jq -e --arg hash "$(sha proof)" '.source_sha256==$hash and .mutation.returned_tags==[1,0]' record >/dev/null
jq '.control.returned_tags[1]=1' observed > edited
reject streaming image core inventory selected edited proof proof cnf lrat
"$exe" frame image core inventory proof lrat > record
jq -e --arg hash "$(sha core)" '.core_sha256==$hash and .instructions==17' record >/dev/null
: > empty
reject frame image core inventory proof empty
"$exe" progress image core inventory proof proof cnf lrat proof cnf lrat > record
jq -e --arg hash "$(sha cnf)" '.guard_proofs.Padded["problem.cnf"]==$hash' record >/dev/null
jq -nc '{padded:false,reached:[4],stack:[],public:[range(10)|[4,"store"]]}' > plain
jq '.padded=true|.public+=[[8,"bzero"]]' plain > padded
"$exe" slots image core inventory plain padded proof lrat proof lrat > record
jq -e '.paths.Padded.public_writes[-1]=={pc:8,kind:"bzero"} and
    .paths.Plain.module=="HeaderSlotPlainCandidate"' record >/dev/null
reject slots image core inventory padded plain proof lrat proof lrat
jq '.public|=.[1:]' padded > edited
reject slots image core inventory plain edited proof lrat proof lrat
echo 'Header receipt controls passed'
