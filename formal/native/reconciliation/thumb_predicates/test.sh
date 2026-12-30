#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/thumb_predicates
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    status=0
    "$bin" "$@" >out 2>err || status=$?
    [ "$status" = 1 ] && [ ! -s out ] || {
        echo "unexpected $1 result for $edit" >&2
        exit 1
    }
}
matches() {
    [ "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2" ] || {
        echo "changed $1" >&2
        exit 1
    }
}
change() {
    edit=$2
    jq -c "$edit" "$1" >changed
    if cmp -s "$1" changed; then echo "inactive edit $edit" >&2; exit 1; fi
}
gzip -dc "$here/observations.json.gz" >raw
for k in pieces programs pairs links setup; do jq -c ".$k" raw >"$k"; done

"$bin" sail pieces >matrix
"$bin" values pieces programs >tables
matches tables d786b7a7c5d4ec8e57f81154e82be646dd64c44531a5c6170010c714a18d9ad5
jq -e --slurpfile m matrix '.sail==$m[0] and .c==.sail and (.c|length)==16' tables >/dev/null
jq -c '.[2]' programs >it
"$bin" trace it >events
matches events 5d64e8e34446e61401660fec12b6cb3c9ca3266a02ab2ec7edd3c18032a4cc19
"$bin" dispatch pairs >selected
matches selected fd68afee329b68df56638fd5a9d3dea2319d140e4fe965a1299ac44252786009
"$bin" setup setup >setup.lean
matches setup.lean 88fc47d16758b9bc7624c4abfa4d771e6f10246c339cab4d5d56296f1bd1c4ea
"$bin" links links >paths
[ "$(cat paths)" = '[[3,6],[6,9]]' ]
echo 'Both condition matrices, 7,168 branch paths, 512 IT traces and 3,584 instruction words matched'

# Preserve the seven distinctions of the original archived controls.
change pieces '.[3] |= sub("ConditionPassed\\(\\)";"ConditionHolds(cond)")'
reject sail changed
[ "$(cat err)" = 'Sail branch gate' ]
for trial in \
    'wrong condition lookup|.[0][3] |= walk(if .=="zPSTATE.zZ" then "zPSTATE.zC" else . end)' \
    'wrong condition lookup|.[1][3][1][2][2][0]=["lit","14"]' \
    'unexpected B T1 decision|.[3][3][2][2]=["var","true"]'; do
    change programs "${trial#*|}"
    reject values pieces changed
    [ "$(cat err)" = "${trial%%|*}" ]
done
change pairs '.[1][] |= if .tag==2852 then .fields[0][1]=7 else . end'
reject dispatch changed
[ "$(cat err)" = 'branch extraction' ]
for filter in '.[1][0][0]|=sub("lit 14";"lit 0")' '.[1][0][6]|=sub("arg 2";"arg 1")'; do
    change setup "$filter"
    "$bin" setup changed >other
    if cmp -s other setup.lean; then exit 1; fi
done

for filter in \
    '.[3][3][43][1][2][2][2][0][1]="10"' \
    '.[3][3][45][1][2][1][2][0][1]="31"' \
    '.[3][3][2][1]="zcond"' \
    '.[3][3][0][1]="zimm8"' \
    '.[3][3][2][2][1]="bogus"' \
    '.[3][3][42][1][2][0][1]="local"' \
    '.[3][3][8][2][2][0]=["var","false"]' \
    '.[1][3][2][1]=1' \
    '.[1][0]="unit"'; do
    change programs "$filter"
    reject values pieces changed
done
for call in __DefaultCond __SetThisInstrDetails SPEPreExecution; do
    change links "walk(if type==\"array\" and .[0]==\"call\" and .[1]==\"$call\" then .[2]=[[\"answer\",5,1]] else . end)"
    reject links changed
done
echo 'Seven source and gate controls preserved. Nine procedure edits and three path edits rejected.'
