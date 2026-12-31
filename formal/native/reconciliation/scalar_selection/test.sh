#!/bin/sh
# Full-cardinality fixture and initial byte pins from the previous reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/scalar_selection
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan="$here/profile.json"
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid scalar selection' err
}
jq -nc -f "$here/fixture.jq" > fixture
jq -r '.csv[] | @csv' fixture > inventory
for part in calls static dynamic bodies edits helpers; do
    jq -cS ".$part" fixture > "$part"
done
"$bin" pool "$plan" inventory > pool
"$bin" select "$plan" inventory calls > selected
matches pool b9be261348d28d23bb805ab76f8e00df7bbc3a13f34ab95fe87cda99a727fe12
matches selected 314b33f07748f58ed08037a77e7ad4be44cbed96048aacb3a42ae817dd9141eb
jq -csS . selected bodies > raw
"$bin" readback "$plan" raw > wire
matches wire a3714289e72d84921d31980fb3f08ed9dbb51c63a72302c466137a61d52f79dc
head -n 1 wire > targets
jq -cs . targets dynamic static > observed
"$bin" report "$plan" observed > report
matches report bcb55b4d0c990188550cf5c882579e8a46859c294f89a1d3f8a82c9ad3b2c69c
jq -e '.[1].sites==266 and .[1].positions==1103 and .[1].targets==127 and .[1].states==24384' report >/dev/null
echo 'Matched 2,090 projection rows, 88 A32 and 39 A64 bodies, 266 sites and 1,103 positions.'

"$bin" edits "$plan" edits > changes
"$bin" helpers "$plan" helpers edits > pairs
matches changes 1473c1c4d604390d6ab64e806375d8a59d7bd2c63fa531f2a8cda8a3986c0127
matches pairs 628057f23e9d7393166f10f2945cfd26937fde829a076167d2282c5670de76c5
jq -c '[.,(map(.[0] as $k | {key:$k,value:(.[1]|split(" ")|map($k+"_"+.))})|from_entries)]' \
    "$here/../scalar_samples/enums.json" > enums
test "$("$bin" ordinals "$plan" enums)" = ok
jq -c keys selected > names
dd if=/dev/zero of=expected bs=52224 count=127 2>/dev/null
for pair in 0:0 1:1 2:2 3:3 4:33; do
    i=${pair%:*}
    j=${pair#*:}
    "$bin" mismatch "$plan" names expected "$i" > changed
    head -n1 changed > descriptor
    jq -c --argjson j "$j" '[.[$j],0,[[$j,"0x0","0x1"]]]' names |cmp - descriptor
    cp expected wanted
    printf '\001'|dd of=wanted bs=1 seek=$((j*52224+8*j)) conv=notrunc 2>/dev/null
    tail -c 6632448 changed |cmp - wanted
done
echo 'Matched the six ordinal tables, four helper edits and five changed post-state descriptors.'

sed 's/family_packet/family/' inventory > bad
reject pool "$plan" bad
sed 's/A1001/A1000/' inventory > bad
reject pool "$plan" bad
head -n 20 inventory > bad
reject pool "$plan" bad
for edit in 'del(.zexecute_aarch32_instrs_A1001)' '.zexecute_aarch32_instrs_A1001=["zR_read"]' \
            '.zexecute_aarch32_instrs_A1001+=["zOther"]' '.zexecute_aarch32_instrs_A1088=["zR_set"]'; do
    jq -c "$edit" calls > bad
    reject select "$plan" inventory bad
done
for edit in 'del(.[0].zexecute_aarch32_instrs_A1000)' 'del(.[1].zexecute_aarch32_instrs_A1000)' \
            '.[1].zexecute_aarch32_instrs_A1001[4]=[]' '.[1].zexecute_aarch32_instrs_A1002[5]=[]'; do
    jq -c "$edit" raw > bad
    reject readback "$plan" bad
done
for edit in 'del(.[1].zexecute_aarch32_instrs_A1000)' '.[0].zexecute_aarch32_instrs_A1000.row.call_sites="x"' \
            '.[1].zexecute_aarch32_instrs_A1000.more=-1' 'del(.[2].zexecute_aarch32_instrs_A1000)'; do
    jq -c "$edit" observed > bad
    reject report "$plan" bad
done
for edit in '.[0].SignedSatQ+=" i > pow2"' '.[0].X_set="x"' '.[1].zread_gpr=""' '.[1].zRmode_set=""'; do
    jq -c "$edit" edits > bad
    reject edits "$plan" bad
done
for edit in '.[1]={}' '.[2]=[1]'; do
    jq -c "$edit" helpers > bad
    reject helpers "$plan" bad edits
done
jq -c '.[1].SRType|=reverse' enums > bad
reject ordinals "$plan" bad
reject mismatch "$plan" names expected 5
reject mismatch "$plan" names edits 0
sed 's/a19dd9/a19dd8/' "$plan" > bad
reject select bad inventory calls
