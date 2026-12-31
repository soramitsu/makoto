#!/bin/sh
# Regression fixtures for the ordered operand source readers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/operand_sources
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
mkdir "$work/cases"
cd "$work/cases"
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

# These digests were measured with the original readers.
jq -c '.expressions' "$cases" >args
"$bin" term args >out
jq -cS . out >term
check term 3cfe4debc40b91a97799e7d58c9a05fd80bec7c4bd2bff27003ae36a0e318abb
for expr in 'x + x + x' 'Zeros(' 'Unknown(x)' 'M[2 .. 1'; do
    jq -cn --arg expr "$expr" '[$expr]' >bad
    reject term bad
done

jq -c '[.sail,.extra_sail]' "$cases" >args
"$bin" sail args >out
jq -cS . out >sail
check sail 20f5a6aae334e3fc6ede10c29467b3e77c7ddf1b68e341b509d34996f66750aa
jq -c '[.extra_sail]' "$cases" >args
"$bin" predicate args >out
jq -cS . out >predicate
check predicate 27ab44e1280760268b82e8695043f50989eaa609b46285896a41f98eddd5bf3c
jq -e '.[0][0].zop==2 and .[0][6].unsupported==null and
       .[0][6].esize==["writes",["lit","64"],["lit","32"],["lit","16"]]' predicate >/dev/null

jq -c '[[.code,(.fields|map_values(.[1]))],[.extra_c,{"zimm8":8}]]' "$cases" >args
"$bin" target args >targets
jq -cS 'map(.[0:5])' targets >target
check target daeb761ad291e7cef0f9f786c3fedec33b616a2bc9c58dc61c46373953e0ab5a
jq -e '.[1][4].zghz32==null and .[1][4].zbad==null and .[1][4].zghz33==null' targets >/dev/null
jq -c 'map(.[0])' args >code
"$bin" generated code >out
jq -cS 'map(.[0:4])' targets >expected
jq -cS . out | cmp expected -
jq -c '.[1:]' args >extra
"$bin" scalar extra >out
jq -cS 'map(.[0:5])' out >scalar
check scalar 00130abdcc58773b4eff9a3d72efde98cf32ca929d58fd772d61acdfbe8da381
jq -e '.[0][4].zghz32==["repeat",["id","zimm8"],["lit","2"]]' scalar >/dev/null
echo 'Sail assignment histories, C dependencies, predicates and scalar replication matched'

jq -cs '.[0][0] as $s | .[1][0] as $t | .[2] | [[$s,$t,.fields,.calls]]' sail targets "$cases" >args
"$bin" bindings args >out
jq -cS . out >bindings
check bindings 31ce9d65fe42d21e76974c3d14e66423589c57d41a6627fa7484b1fe817b25d2
jq -c '.[0][3]=[["binding","d","zdshadowz31",0],["named","d","zdshadowz31",0],
    ["trace","m","zghz34",0],["trace","n","zghz35",0],["binding","D","zD",0]]' args >queries
"$bin" query queries >out
jq -cS . out >query
check query 0b9a6613da9ec2604017dd1060a3975623122b41c7426145bc951a7fa5d4355b
jq -cs '.[0][0] as $s | .[1][0] as $t | .[2] |
    [[$s,$t,.fields,[[0,.calls[0]]],.types,{},.code]]' sail targets "$cases" >observed
"$bin" observation observed >out
jq -cS . out >observation
check observation 9e175cb73cbb9f0d98442edd732202bed1846513d99489d2e388dfe70337fa19

# Reparse each changed source or write before comparing producers.
for edit in 'sub("RECREATE\\(lbits\\)\\(&zghz33\\);";"")' \
            'sub("zdshadowz31 = zd";"zdshadowz31 = zM")' \
            'sub("sail_unsigned\\(&zghz34";"sail_signed(&zghz34")' \
            'sub("INT64_C\\(0\\)";"INT64_C(1)")'; do
    jq -c "[[(.code|$edit),(.fields|map_values(.[1]))]]" "$cases" >edited
    "$bin" target edited >changed
    jq -cs '.[1][0] as $t | .[0] | .[0][1]=$t' args changed >bad
    reject bindings bad
    test -s err
done
jq -c '[.sail|sub("UInt\\(M\\)";"SInt(M)")]' "$cases" >edited
"$bin" sail edited >changed
jq -cs '.[1][0] as $s | .[0] | .[0][0]=$s' args changed >bad
reject bindings bad
grep -q 'different operand operation signed vs unsigned' err
jq -c '.[0][3][0][1] |= .[0:1]+[.[2],.[1]]+.[3:]' args >swapped
reject bindings swapped
jq -c '.[0][3][0][0]=1' observed >bad
reject observation bad
echo 'Ordered producers, dependency identities and atom observations matched, seven edits rejected'
