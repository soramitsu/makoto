#!/bin/sh
# Replay the table, counter and summary fixtures without Lean or an emulator.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$tmp/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
if [ "$#" = 0 ]; then
    bin=$(build relocation)
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
independent=${HANDLER_CHECKS:-$(build handler_checks)}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
refuse() {
    rc=0
    "$bin" "$@" >partial 2>err || rc=$?
    test "$rc" = 1
    test ! -s partial
}
cd "$tmp"
fixture=$here/fixtures
template=$here/RelocatedTable.lean.in
gzip -dc "$fixture/image.gz" >image
gzip -dc "$fixture/instructions.gz" >decoded
"$bin" plan >plan.json
test "$(digest plan.json)" = 391e7206ca56583a8f6cd28c15e31a26c267b853aa2a29cd1c12b909b6336741
"$bin" table image decoded "$template" >table.lean
test "$(digest table.lean)" = 2ed39929207878ab87341e1cf91104b2eb1b5c0fc1f373e311aa131d6e026d67

# The independent bit decoder checks every site before checking the
# published module digest. Only the latter must fail on a modeled batch.
rc=0
"$independent" table image table.lean >partial 2>err || rc=$?
test "$rc" = 1
test ! -s partial
grep -Fxq 'handler table module' err
jq 'map_values(reverse)' decoded >backwards
"$bin" table image backwards "$template" | cmp - table.lean
sed 's/1468/1469/' "$template" >changed.lean
refuse table image decoded changed.lean
for edit in 'del(.batch[0])' '.closure[0][1]+=1' '.batch[1]=.batch[0]' \
            '.counter[0][5]=false' '.batch[1][2]="ret"' '.counter[1][4]=1' \
            '(.counter[]|select(.[2]=="adrp")|.[4])=409601'; do
    jq -c "$edit" decoded >bad
    refuse table image bad "$template"
done
fields=$fixture/fields.json
"$bin" fields "$fields" >masks
test "$(digest masks)" = cb5549f469eda7a1a7b9421c68e98feea482a47848f9a60ee5c87736ca30d0e0
for edit in 'del(.[-1])' '.[0][1].Rs=11' '.[8][1].Rn=10' '.[3][0]=[0]' '.[2][0]+=[55]'; do
    jq "$edit" "$fields" >bad
    refuse fields bad
done
observed=$fixture/observed.json
jq .rejected "$observed" >rejections
"$bin" controls rejections >got
jq -Sc .rejected "$observed" >expected
jq -Sc . got | cmp - expected
for edit in 'del(.sleigh)' '.["0x214cc"]="unknown"' '.sleigh=null'; do
    jq "$edit" rejections >bad
    refuse controls bad
done
"$bin" report image "$observed" >result.json
test "$(digest result.json)" = 81ec6386e19171b05161efe83796a0adeedc52dfcdaae24112d7325fb3c646a1
jq '.rejected={} | .handler.rejected={}' "$observed" >plain
"$bin" report image plain >result.json
test "$(digest result.json)" = 13da8c34003aa4bbcf541d370b8f176671eb671fd676fcd5afafc433a3e5e2ab
for edit in '.image_sha256="other"' '.verified_image="other"' '.pending=20' 'del(.costs[0])' \
            '.costs[1][2]=1' 'del(.first_masks["525"])' '.sail="other"' '.sla="other"' \
            '.certificate[0]="wrong"' 'del(.rejected.sleigh)'; do
    jq "$edit" "$observed" >bad
    refuse report image bad
done
"$independent" expected >handler
summary=$here/../isa_checks/summary.json
"$bin" attach "$summary" handler >combined
test "$(digest combined)" = abfaa343a2fee90f4a6bef712a4ccef4858bef179f3ca69ca8e087c566911fcd
for edit in '.[0].batch_sha256="different"' '.[1].sla="other"' '.[1].stop_pc+=4' \
            '.[2].words-=1' '.[2].kinds.ret-=1' '.[2].extension.certificate=[]' \
            '.[2].extension.local_paths+=1' '.[2].handler.rejected=[]' '.[2].handler.words+=1' \
            '.[2].layout.counter+=1' 'del(.[2].modules.HandlerTrace.theorems[0])'; do
    jq "$edit" "$summary" >bad
    refuse attach bad handler
done
echo 'Checked 1,468 relocation sites, 20 counter instructions and 33 Lean report slots.'
