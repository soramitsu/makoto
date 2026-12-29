#!/bin/sh
# Check the observation and edit protocols without a release image or Lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/guard-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/guard_entries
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
    grep -q 'invalid guarded entry observations' err
}
printf init >kind
echo '{"fns":[{"name":{"module":"sha2","name":"new"}},{"name":{"module":"sha512","name":"new"}}]}' >core
echo '[[0,4,0,4],[1,12,8,4]]' >ranges
echo '{"start":4,"rows":[{"start":4,"size":4},{"start":12,"size":4}]}' >observed
echo '{"rows":[{"name":"sha2::new","fid":0,"site":{"start":4},"depth":16},
               {"name":"sha512::new","fid":1,"site":{"start":12},"depth":32}]}' >input
echo '{"sha2":[1],"sha512":[2]}' >samples
printf '1111----2222' >code
printf '100000000000000020000000' | xxd -r -p >depths
"$entries" jobs >requests
"$entries" init >rows
jq -e 'map([.name,.start,.depths,.samples])==[["sha2",4,[16],[1]],["sha512",12,[32],[2]]]' rows >/dev/null
"$entries" raw >combined
[ "$(cat combined)" = 11112222 ]
echo '["checked",[{},{}]]' >generated
"$entries" gather >complete
printf checked >compiled
cp code image
"$entries" result >accepted
[ "$(head -n1 accepted)" = "2 constructors protected" ]
echo changed >>compiled
reject result
echo '[]' >ranges
reject jobs
printf '00000000' | xxd -r -p >depths
reject init

# Five protected fixtures and one closed unit stub. Changing the stub
# or adding a parameter must prevent generation of the batch.
printf frame >kind
jq -n '{fns:[range(6) | {name:{module:"frame",name:("test"+tostring)},ret:"Unit",
                         test:true,effects:[],requires:[],params:[]}]}
       | .fns[5].name.name="segmented_checksum_has_identical_crc_across_each_join"' >core
jq -n '[range(6) | [.,4+8*.,8*.,8]]' >ranges
jq -n '{rows:[range(5)|{name:("frame::test"+tostring),fid:.,site:{start:(4+8*.)},depth:16}]}' >input
dd if=/dev/zero of=code bs=8 count=5 2>/dev/null
printf '00008052c0035fd6' | xxd -r -p >>code
"$entries" jobs >requests
[ "$(wc -l <requests)" -eq 5 ]
cp code saved
echo altered >code
reject jobs
mv saved code
jq '.fns[0].params=[{}]' core >changed
mv changed core
reject jobs

# Use four real instruction pairs. The frame interpreter takes the
# mutation in its request. The other observers take edited binary code.
jq -c '.[]' "$here/controls.json" >cases
while read -r row; do
    printf '%s' "$row" >case.json
    jq -rj '.kind' case.json >kind
    jq -c '{site:{start:.edit.pc}}' case.json >request
    jq -c '["",{},(if .kind=="frame" or .kind=="sha" then [.edit,""] else .edit end)]' case.json >generated
    jq -rj '.raw' case.json | xxd -r -p >raw
    "$entries" change >result
    if [ "$(cat kind)" = frame ]; then
        jq -es '.[0].mutation==.[1].edit' result case.json >/dev/null
    else
        [ "$(xxd -p result)" = "$(jq -r '.expected' case.json)" ]
    fi
    echo bad >raw
    reject change
    jq '.site.start+=4' request >changed
    mv changed request
    reject change
done <cases
echo 'Checked constructor ranges, closed fixture selection, four altered instructions and 13 refusals'
