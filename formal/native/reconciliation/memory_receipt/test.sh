#!/bin/sh
# The generator uses no observer data. Compare against the complete
# clean/monitored transcripts from the local reconstruction.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$tmp/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
}
if [ "$#" = 0 ]; then
    build memory_receipt
    bin=$tmp/memory_receipt/target/debug/memory_receipt
else
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
if [ -z "${MOPS_TRIALS:-}" ]; then
    build mops_trials
    MOPS_TRIALS=$tmp/mops_trials/target/debug/mops_trials
fi
fixture=$here/../mops_trials/fixtures
"$MOPS_TRIALS" generate "$fixture/selectors.json" "$fixture/words.json" > "$tmp/packet"
cd "$tmp"
plan=$here/profile.json
controls=$here/../overlap_choices/claims.json
reject() {
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1 && test ! -s out && grep -q 'invalid integrated memory' err || exit 1
}
verify() {
    test "$(shasum -a 256 "$1" | cut -c1-64)" = "$2"
}
"$bin" prepare "$plan" packet >stage
head -n 1 stage >header
# Keep the byte check before jq, which may round uint64 values.
verify header 5bd5fe40e6d387d5ac6cae05892b7ac4c75b19f5b2b5965ea2c800b4a197514d
jq -e '.[1].trials|length==3648' header >/dev/null
jq -e '.[3]|length==5184 and .[0][0]=="combined" and .[3072][0]=="policy"' header >/dev/null
jq -cS '.[2]' header >report
verify report 06a0bdbaef0c668894d03699722157f7bd4e500f3096d324024c62525d6b79cc
tail -n +2 stage >observed
verify observed c1d60250f324ad2a747022ddcc220118d11a63f50725cf1bb86d40ec4effc276
head -c 23 packet >bad
reject prepare "$plan" bad
cat packet >bad
printf '\377' | dd of=bad bs=1 seek=309 conv=notrunc 2>/dev/null
reject prepare "$plan" bad
reject prepare packet packet

xz -dc "$here/replies.bin.xz" >replies
verify replies 8139b9e8967118dee9cd47cc27cf20fce1b142673f9d942712ff772cd4e88c42
test "$("$bin" compare "$plan" packet replies)" = ok
cp replies bad
for offset in 0 8 6516 13024 51904767; do
    printf '\377' | dd of=bad bs=1 seek="$offset" conv=notrunc 2>/dev/null
    reject compare "$plan" packet bad
    case $offset in
        8) grep -q 'combined clean state trial 0 record 0 offset 0' err ;;
        6516) grep -q 'combined monitored state trial 0 record 0 offset 0' err ;;
        13024) grep -q 'combined access trial 0 record 0 offset 0' err ;;
        51904767) grep -q 'policy access trial 3647 record 3 offset 31' err ;;
    esac
    dd if=replies of=bad bs=1 skip="$offset" seek="$offset" count=1 conv=notrunc 2>/dev/null
done
head -c 6507 replies >bad
reject compare "$plan" packet bad
echo x >>replies
reject compare "$plan" packet replies

# The root's last source guard is removed by C generation.
jq -cn '[range(10)|[[[0,8,.]],("target"+tostring)]] as $a |
    [[1],[1],3,3,$a,($a|.[9][0]=[]),null]' >routes
"$bin" routes "$plan" routes >found
jq -e --slurpfile found found '.[5]==$found[0]' routes >/dev/null
for expr in '.[0]=[]' '.[3]=4' '.[4][1][0]=[]' '.[5][9][1]="other"' '.[5][9][0]=[[1,1,1]]' '.[6]=1'; do
    jq "$expr" routes >bad
    reject routes "$plan" bad
done

# Module bodies and dependencies are checked by the separate kernel reader.
digest=$(shasum -a 256 "$here/../SemanticsChoices.lean" | cut -c1-64)
jq -cn --arg d "$digest" '[range(79)|{key:("m"+tostring),value:$d}] |
    from_entries + {SemanticsChoices:$d}' >names
jq -cn '[range(37)|["src/instrs64.sail",.,"zdecode_inner"]]' >sites
"$bin" choice "$plan" "$controls" sites names >choice
jq -e '(.negative|length)==9 and (.uses|length)==37 and (.modules|length)==80' choice >/dev/null
jq -c 'del(.m3)' names >bad
reject choice "$plan" "$controls" sites bad
reject choice "$plan" "$plan" sites names
reject choice "$plan" "$controls" names names
jq -c --arg d "$digest" '[.,214,(.modules|map_values("log")),
    {policy:$d,alternate:$d},{"choices.patch":$d,"trial.c":$d,
    "observations.json":$d,"SemanticsChoices.lean":$d}]' choice >receipt
"$bin" seal "$plan" receipt >sealed
jq -e '.audited==214 and (.logs|length)==80 and (.artifacts|length)==4' sealed >/dev/null
for expr in '.[1]=0' 'del(.[2].m3)' '.[2]|=(del(.m3)+{other:"log"})' '.[3].policy="x"' \
            'del(.[4]["trial.c"])' '.[4]["SemanticsChoices.lean"]=("0"*64)'; do
    jq "$expr" receipt >bad
    reject seal "$plan" bad
done
printf '%s\n' '{"a":"0\n","b":"1\n","c":"2\n","d":"3\n","e":"4\n"}' >cases
for n in 0 1 2 3 4; do
    printf '\002\000\000\000\000\000\000\000%s\n\000\000\000\000\000\000\000\000' "$n"
done >answers
test "$("$bin" resets "$plan" cases answers)" = ok
head -c 89 answers >bad
reject resets "$plan" cases bad
printf '\001' | dd of=answers bs=1 seek=10 conv=notrunc 2>/dev/null
reject resets "$plan" cases answers
echo 'Checked 3,648 trials, 5,184 process pairs, 264 setup rows, both policy receipts and 27 refusals.'
