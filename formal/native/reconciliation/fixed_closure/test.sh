#!/bin/sh
# Exercise all caller, lane and trace counts without the production archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/fixed_closure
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
    grep -q 'invalid FPToFixed evidence' err
}

digest() {
    printf %s "$1" | shasum -a256 | cut -c1-64
}
caller=$(digest 'zFPToFixed()')
decoder=$(digest 'decode()')
jq -nc --slurpfile plan "$plan" --arg caller "$caller" --arg decoder "$decoder" \
    -f "$here/fixture.jq" > fixture
for key in parents bodies fixed sites; do jq -cS ".$key" fixture > "$key"; done
"$bin" names "$plan" parents > names
jq -cS keys bodies > wanted
jq -cS sort names | cmp - wanted
"$bin" bind "$plan" parents bodies > joined
jq -cS '.[0]' joined | cmp fixed -
jq -cS '.[1]' joined | cmp sites -
jq -r '.[]|[.width,.count,.word]|@tsv' fixed | awk -f "$here/fixture.awk" | xxd -r -p | cat > wire
"$bin" traces "$plan" wire fixed > trace
head -n1 trace | jq -e '.[2]=={programs:1174,steps:155132,snapshots:156306}
    and (.[1]|length)==1174 and .[1][384][0]=="nan"
    and .[1][384][4]==0 and (.[1][-1]|.[1]+.[2])==625224' >/dev/null
matches names 6c7c310a6b60a1d3c809d037c0054d1548575d69fbbc3268bdd506da32007285
matches joined 30545a24a5c884b3292bd836e484dd91290f8eddb742f9841258d80f41e1ae4b
matches trace 6b99aefc81b4d5477159f2ed2b49dc549ab0d5b491c8d97b1e4da00fb0266338
echo 'Matched two FPToFixed callers, 40 sites, 80 forms, 384 control trials and 790 lane exceptions.'
for edit in '.[1].ConcreteVector="wrong"' '.[1].ConcreteVectorBits="wrong"' \
            '.[1].ConcreteVectorDecode="wrong"' '.[0].vector["ConcreteVector.lean"]="wrong"' \
            '.[0]["vector-bits"]["ConcreteVectorBits.lean"]="wrong"' \
            '.[0].vector["arithmetic.json"]|=(fromjson|del(.[1])|tojson)' \
            '.[0].vector["forms.json"]|=(fromjson|.[0].tag=44|tojson)' \
            '.[0].vector["forms.json"]|=(fromjson|.[0].to_float=true|tojson)' \
            '.[0]["vector-decode"]["decoders.json"]|=(fromjson|.[0].family="reverse"|tojson)' \
            '.[0]["vector-decode"]["decoders.json"]|=(fromjson|.[0].tag=2|tojson)'; do
    jq -c "$edit" parents > bad
    reject names "$plan" bad
done
jq -c '.[1]' names > key
jq -c --slurpfile key key '.[$key[0]]="mismatch"' bodies > bad
reject bind "$plan" parents bad
jq -c 'del(.inner32)' bodies > bad
reject bind "$plan" parents bad
for text in 'unrelated()' 'zFPToFixed() zFPToFixed()'; do
    jq -c --slurpfile key key --arg val "$text" '.[$key[0]]=$val' bodies > changed
    jq -c --arg hash "$(digest "$text")" \
        '.[0].vector["arithmetic.json"]|=(fromjson|.[1].generated=$hash|tojson)' parents > matched
    reject bind "$plan" matched changed
done
for edit in 'del(.[0])' '.[0].width=32' '.[0].count=2' '.[1].word=1234'; do
    jq -c "$edit" fixed > bad
    reject traces "$plan" wire bad
done
# The first 384 records occupy 111,952 words plus 70 bytes per header.
first=$((111952*4+384*70))
for pos in 0 2 69 "$first" "$((first+1))"; do
    cp wire bad
    printf '\376' | dd of=bad bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject traces "$plan" bad fixed
done
{ cat wire; printf x; } > bad
reject traces "$plan" bad fixed
{ cat "$plan"; printf '\n'; } > bad
reject names bad parents
echo 'Rejected 25 changes to inherited modules, sites, bodies, lane controls, traces and profile.'
