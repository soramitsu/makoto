#!/bin/sh
# Sparse image retains both bodies, their constant pools, loader names
# and original addresses. See README.md for the extraction boundaries.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-initial.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
case $# in
    0) cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       tool=$tmp/target/debug/initial_effects ;;
    1) case "$1" in /*) tool=$1 ;; *) tool=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
gzip -dc "$here/fixture/core.json.gz" >core
gzip -dc "$here/fixture/words.gz" >words
cp "$here/fixture/ranges.json" ranges
cp "$here/fixture/index.json" index
"$tool" compare words core ranges index >packet
head -n 1 packet >report
cmp "$here/fixture/report.json" report
tail -n +2 packet >ShaInitial.lean
"$tool" samples words core ranges index >observed
shasum -a 256 -c - <<'EXPECTED'
a82329da6f7e436688194fd2cc399025c22fd6f2a07743aadb54d0cf10a5dee1  ShaInitial.lean
35752178d17cbd7c94d38fd80ee1fe1039c69e43cf8966ef320ba7a7c7f55f58  observed
EXPECTED

refuse() {
    status=0
    "$tool" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "failed refusal: $*" >&2
        exit 1
    fi
}
"$tool" baselines core >all
refuse baselines core extra
jq '.fns[18] = .fns[6]' core >duplicate
refuse baselines duplicate
: >single
for fid in 6 18; do
    if [ "$fid" = 6 ]; then name=sha2; tags=1; else name=sha512; tags=4; fi
    tag=0
    while [ "$tag" -lt "$tags" ]; do
        jq "{types,fn:.fns[$fid],tag:$tag}" core >request
        "$tool" source request >actual
        cat actual >>single
        od -An -v -tu1 actual | xargs >values
        jq -r ".[\"$name\"][$tag][0]|join(\" \")" observed >expected
        cmp values expected
        tag=$((tag+1))
    done
    jq ".tag=$tags" request >bad
    refuse source bad
done
cmp all single

# Fail closed on an out-of-bounds store, a missing return, unaligned SP,
# a wrong restored register, a damaged canary load, or a backward loop.
edit() {
    cp words altered
    printf '%b' "$2" | dd of=altered bs=1 seek="$1" conv=notrunc 2>/dev/null
}
reject_edit() {
    edit "$@"
    refuse compare altered core ranges index
    refuse samples altered core ranges index
}
reject_edit 1613 '\0065'
reject_edit 1648 '\0301'
reject_edit 1537 '\0007'
reject_edit 1640 '\0374'
reject_edit 1556 '\0251'
reject_edit 5188 '\0000\0000\0000\0124'

# A changed constant offset is still executable. The right hand side
# changes independently and the equality is false.
edit 5221 '\0305'
"$tool" samples altered core ranges index >changed
jq -e 'any(.sha512[]; .[0] != .[1])' changed >/dev/null
jq -c '[.sha512[][0]]' observed >original
jq -c '[.sha512[][0]]' changed >unchanged
cmp original unchanged
for change in '.fns[6].requires=[false]' '.fns[18].params[0].mode="Ref"' \
    'del(.fns[18].body[0].kind.Switch.arms[-1])' '.fns[6].ret.Struct=2' \
    'del(.fns[6].body[0].kind.Let.rv.Array[-1])' '.fns[18].body[0].kind={"Blank":{}}'; do
    jq "$change" core >bad
    refuse compare words bad ranges index
done
for change in 'del(.[0])' '.[0]=.[1]' '.[1][3]=212' '.[0][2]=999999'; do
    jq "$change" ranges >bad
    refuse compare words core bad index
done
for change in '.patches=[]' '.patches[0][3]=2' '.dylibs[0][0]=0' '.segments[0][5]=7'; do
    jq "$change" index >bad
    refuse compare words core ranges bad
done
refuse compare words core ranges index extra
echo 'Matched 5 constructor results and 82 reachable words. Checked malformed inputs and an unequal execution.'
