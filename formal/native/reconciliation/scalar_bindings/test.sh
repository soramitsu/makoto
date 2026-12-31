#!/bin/sh
# Regression fixtures for the scalar operand bindings.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/scalar_bindings
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    if "$bin" "$@" >out 2>err; then
        echo "accepted edited $1 inputs" >&2
        exit 1
    else
        status=$?
        [ "$status" = 1 ] && [ ! -s out ] || exit 1
    fi
}

cases=$here/cases.json
check() {
    [ "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2" ] || {
        echo "changed $1 fixture" >&2
        exit 1
    }
}

# Reconstruct the two original reader records from independently
# recorded Sail and C observations. One scale is local, one inlined.
jq -c 'map(.[0])' "$cases" >raw
"$bin" prepare raw >prepared
jq -cS . prepared >out
jq -cS 'map(.[1][0])' "$cases" | cmp out -
jq -cs '.[0] as $p | .[1] | [to_entries[] | .key as $k | .value[1] | .[0]=$p[$k]]' prepared "$cases" >observed
"$bin" collect observed "$here/constants.json" >records
jq -cS . records >out
jq -cS 'map(.[2])' "$cases" | cmp out -
"$bin" choices records >locals
jq -e '.==[["zdecode_direct","scale","zscale"],["zdecode_inline","scale","zghz31"]]' locals >/dev/null
reject guarded records

# Match the prior reader's diagnostics for changes to identity, opcode
# slices, parameter order, emitted arguments and producer traces.
for pair in \
    'changed call|.[0][2]="zexecute_other"' \
    'different decoder field binding|.[0][7]="Other"' \
    'different decoder field binding|.[0][8][0]=[1,5]' \
    'field order|.[0][12]|=sub("uint64_t zD";"uint64_t zX")' \
    'wrong emitted slot|.[0][12]|=sub("zexecute_demo\\(zdelta\\)";"zexecute_demo(zother)")'; do
    jq -c "${pair#*|}" raw >bad
    reject prepare bad
    [ "$(cat err)" = "${pair%%|*}" ]
done
for pair in \
    'altered producer|.[0][0][1][0][5]=["lit","2"]' \
    'wrong leaf D|.[0][2][4].zoffset=["unsigned",["id","zM"]]' \
    'scale scratch|.[1][2][4].zghz31=["writes",["lit","1"]]' \
    'recursive local|.[0][1][6].scale=["id","scale"]'; do
    jq -c "${pair#*|}" observed >bad
    reject collect bad "$here/constants.json"
    [ "$(cat err)" = "${pair%%|*}" ]
done
echo 'Scalar field and slot bindings, direct and inlined locals, nine edited observations rejected'

# Full-size position and catalog observations are fixtures only.
gzip -dc "$here/positions.json.gz" >positions
"$bin" select positions >raw
jq -cS . raw >selected
check selected 1434443ea5fb9f8db68ee39c2b451fa85f01402beb2f78f16a7b06821863c9db
jq -e 'length==1261 and ([.[]|length]|add)==2666' selected >/dev/null
jq -c 'map(select(.[8]=="scalar"))|.[0:1]' positions >short
"$bin" sample short >out
reject select short
gzip -dc "$here/catalog.json.gz" >catalog
jq -e --slurpfile c "$here/constants.json" '.[0]==$c[0]' catalog >/dev/null
jq -c '.[1]' catalog >records
"$bin" guarded records >raw
jq -cS . raw >guarded
check guarded b6f880de6185e3e7a6f74eb19f6befeb51717a9baab87e1e5a3e394b33e90204
echo '2,666 scalar positions in 1,261 decoders and all 576 guarded locals matched'
