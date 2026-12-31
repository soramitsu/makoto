#!/bin/sh
# Replay a recorded Capstone trace and check independent source extraction.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/handler_checks"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}
"$bin" fixture >image
test "$(digest image)" = 4b0a3e0c4d94169ce8cb27a7b6acdbf971712a45cd2c857243a339da8f30ffad
test "$("$bin" bind image "$here/observed.json")" = 7aa5f546de07ca4d8a2a86604b6aa3ff5cf4105959d5f448038960408d10ba92
"$bin" transfers >plan
test "$(digest plan)" = 7babeb9e1f95c6e3cbdacdc52c56eea7b52907284b1933a4baf6f421e932df5b

# Reject even matching edits to the decoded word and the actual image.
printf '[136392,[]]' >missing
reject 'handler coverage' bind image missing
alter() {
    sed "$1" "$here/observed.json" >edit
    reject "handler $2" bind image edit
}
alter 's/4295252860/4295252856/' pc
alter 's/4295231740/4295231744/' edge
alter 's/4295231740,true/4295231740,false/' predicate
alter 's/4295254140,false,true/4295254140,false,false/' 'link write'
alter 's/136392/136396/' boundary
cp image changed
printf '\051' | dd of=changed bs=1 seek=$((0x46094)) conv=notrunc 2>/dev/null
reject 'handler word' bind changed "$here/observed.json"
sed 's/28008052/29008052/' "$here/observed.json" >edit
reject 'handler digest' bind changed edit

site() {
    test "$("$bin" row "$(($1))" image)" = "⟨$1, $2, .$3, $4⟩"
}
site 0x45b98 0x97fffa79 call 0x4457c
site 0x408cc 0x37000189 conditional 0x408fc
site 0x45ff4 0xb50001c4 conditional 0x4602c
site 0x45ffc 0xd0fffe69 page 0x13000
site 0x46028 0x14000012 branch 0x46070
site 0x46094 0x52800028 next 0x46098
"$bin" rows image >rows.out
test "$(digest rows.out)" = 8d802a39e6ab74e56961b92da7385bd8283156e912d6056234c41446eb7c6e0f
printf 'def sites : List Site := [\n  ' >header
cat header rows.out >source
printf '#eval 0\n' >>source
reject 'handler table module' table image source
sed '2s/0x3084/0x3080/' source >repeated
reject 'handler table rows' table image repeated

# Six trusted modules, two generated ones checked by separate readers.
printf '%s' '[["LinkedMach",true],["LinkedMachImage",true],["Relocated",true],["RelocatedTable",true],["CounterTrace",true],["HandlerTrace",true],["HandlerMemory",true],["HandlerClosed",true]]' >imports
: >original
printf '#eval 0\n' >edited
set -- original original original original original original
set -- "$@" original original original original original original
test "$("$bin" inventory imports "$@")" = true
sed 's/Relocated",true/Relocated",false/' imports >mutable
reject 'mutable Lean source' inventory mutable "$@"
sed 's/Relocated"/Unknown"/' imports >unknown
reject 'handler source inventory' inventory unknown "$@"
sed 's/HandlerMemory/HandlerTrace/' imports >duplicate
reject 'handler source inventory' inventory duplicate "$@"
changed_source() {
    reject "different Lean source $1" inventory imports \
        original original original original original original \
        "$2" original "$3" original "$4" original
}
for name in HandlerTrace HandlerMemory HandlerClosed; do
    sed "s/,\\[\"$name\",true\\]//" imports >missing
    reject 'handler source inventory' inventory missing "$@"
    sed "s/$name/SWAP/;s/LinkedMach\"/$name\"/;s/SWAP/LinkedMach/" imports >shuffled
    reject 'handler dependency order' inventory shuffled "$@"
done
changed_source HandlerTrace edited original original
changed_source HandlerMemory original edited original
changed_source HandlerClosed original original edited

# Compare both control sets to the live interpreter's recorded answers.
"$bin" requests audit >audit.out
"$bin" requests stack >stack.out
test "$(digest audit.out)" = 8a3de5dde0b9749806f6187bbfbffc5c0d5f620523dc3d01e3f61abbb946ea33
test "$(digest stack.out)" = d5977ddd491d014697855942db5e23b30965c2ed0e0b2a7f8ae3cac63687a57a
printf '%s' '["handler coverage","handler edge","handler address","handler transfer count","handler register x18","handler register x10"]' >faults
printf '%s' '["handler transfer type","handler transfer value","handler byte or lane"]' >spills
"$bin" check audit faults >actual
cmp actual faults
"$bin" check stack spills >actual
cmp actual spills
reject 'unexpected handler rejection' check audit spills
reject 'unexpected handler rejection' check stack faults
# The steps include the seven cumulative stack depths, tagged register
# operands and all 91 original successor PCs. Keep both mutation suites
# distinct, even when the report itself is not requested by a caller.
"$bin" steps >steps.json
test "$(digest steps.json)" = 17b008412670bfcc79f7eef99fda9c7287a39e5e07c4cc881af92935bda12b4a
"$bin" expected >expected.out
test "$(digest expected.out)" = e2d2ba398d9e9ff5c696989c634f3fff409cc4723894841eb7a9823a0f829618
jq -c .transfers steps.json >selected
jq -c . plan |cmp - selected
jq -n --slurpfile a faults --slurpfile b spills '[[8,53,608,418],$a[0],$b[0]]' >answers
"$bin" report image "$here/observed.json" answers >report.out
test "$(digest report.out)" = e601c7b849d65787084a317fbf8b524ec5211ba0769b05dde95f6dfdaec9d4a2
for n in 1 2 3; do
    jq --argjson n "$n" '.[:$n]' answers >partial
    "$bin" report image "$here/observed.json" partial >report.out
    jq -e --argjson n "$n" --slurpfile ref expected.out '
        (del(.rejected,.stack_controls)==$ref[0]) and
        ((.rejected|length)==(if $n>=2 then 6 else 0 end)) and
        ((.stack_controls|length)==(if $n==3 then 3 else 0 end))' report.out >/dev/null
done
for n in 0 1 2 3; do
    jq --argjson n "$n" '.[0][$n]+=1' answers >partial
    reject 'handler inventory' report image "$here/observed.json" partial
done
for change in 'del(.[1][2])' '.[1][3]=null' '.[2]|=reverse' '.[2]=.[1]'; do
    jq "$change" answers >partial
    reject 'unexpected handler rejection' report image "$here/observed.json" partial
done
printf '[136392,[]]' >absent-ops
reject 'handler coverage' report image absent-ops answers
echo 'Checked 91 fetches, 1,468 sites, eight imports and nine handler controls.'
