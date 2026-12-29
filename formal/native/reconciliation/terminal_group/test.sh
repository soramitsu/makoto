#!/bin/sh
# Check masked decoding, terminal traces, the boot driver and theorem order.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/terminal_group
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid terminal dispatch proof'
}

cd "$dir"

expect f1e3d201afbd9ed7a25bd1f9edd7d135b744d2a35d657625e2b136829c9bb14b driver "$here/../thumb_machine.c"
printf '%s' 'int main() {}' >broken
reject driver broken

# The constrained path ends before the final decoder call. The other
# example issues IT first with a zero mask, then enters the terminal row.
cat >tables <<'JSON'
[{"T16":[
{"tag":2911,"target":"it","location":"","nested":false,"need":[[8,4,15]],"avoid":[],"invalid":[],"fields":[[4,4],[0,4]]},
{"tag":2912,"target":"leaf","location":"","nested":false,"need":[[8,4,15]],"avoid":[],"invalid":[],"fields":[]},
{"tag":3894,"target":"bad","location":"s","nested":false,"need":[[0,1,1]],"avoid":[],"invalid":[[0,0]],"fields":[]}
]}, {}, {}]
JSON
printf '%s' '{"leaf":{},"bad":{}}' >names
printf '%s' '[3894]' >forced
"$bin" examples tables names forced >samples
test "$(cat samples)" = '{"leaf":{"mode":2,"tag":2912,"forced":false,"word":3840},"bad":{"mode":2,"tag":3894,"forced":true,"word":1}}'
test "$("$bin" plan samples)" = '[["bad",2,1,16],["leaf",2,3840,16]]'
"$bin" retry tables samples >proof
grep -Fq '.entry 2912 [(2911,"it",[0, 0]),(2912,"leaf",[])]' proof
grep -Fq '.error 3894 [] ⟨5,0⟩' proof
reject boot tables samples
sed 's/2912/2913/' samples >broken
reject retry tables broken
sed 's/\[0,0\]/[0,1]/' tables >broken
reject steps broken samples
printf '%s' '{"ghost":{}}' >broken
reject examples tables broken forced
awk 'BEGIN { printf "[\""; for(i=0;i<56;i++) printf "%d ",i; print "\\n\"]" }' >state
"$bin" parse state >result
grep -Fq '53,54,55' result
sed 's/54 //' state >broken
reject parse broken
reject inspect samples result

# Check the condition argument and the spelling of all six conclusions.
printf '%s' '{"f":{"conditional":true,"guards":["assertCond"],"leaf":"pure"}}' >handlers
printf '%s' '{"f":[["cond","zcond",4]]}' >bindings
printf '%s' '{"sail":[[],[]],"c":[[],[]]}' >predicates
"$bin" calls handlers bindings predicates >proof
grep -Fq 'if fn = "f" then some ⟨true,[.assertCond],.pure⟩ else' proof
sed 's/,4/,5/' bindings >broken
reject calls handlers broken predicates
cat >reports <<'JSON'
{"TerminalStep":"'NiuePay.TopControl.Terminal.exits' does not depend on any axioms\n'NiuePay.TopControl.Terminal.body' does not depend on any axioms\n'NiuePay.TopControl.Terminal.restrict' does not depend on any axioms",
 "TerminalProgram":"'NiuePay.TopControl.Terminal.predicates' does not depend on any axioms\n'NiuePay.TopControl.Terminal.sizes' does not depend on any axioms\n'NiuePay.TopControl.Terminal.step' depends on axioms: [propext, Classical.choice, Quot.sound]"}
JSON
test "$("$bin" call-claims reports)" = ok
for edit in 's/exits/body/' 's/propext/sorryAx/' 's/TerminalStep/Other/'; do
    sed "$edit" reports >broken
    reject call-claims broken
done
for task in retry boot; do
    if [ "$task" = retry ]; then
        count=30; name=TopControl.Retry; deps=propext
    else
        count=48; name=Dispatch.Boot; deps='propext, Classical.choice, Quot.sound'
    fi
    : >proof
    : >logs
    i=0
    while [ "$i" -lt "$count" ]; do
        printf '#print axioms claim%d\n' "$i" >>proof
        printf "'NiuePay.%s.claim%d' depends on axioms: [%s]\n" "$name" "$i" "$deps" >>logs
        i=$((i+1))
    done
    test "$("$bin" "$task-claims" proof logs)" = ok
    sed '1d' logs >broken
    reject "$task-claims" proof broken
    sed 's/claim3/claim0/' logs >broken
    reject "$task-claims" proof broken
done
echo 'Checked the boot driver, masked samples, constrained and retry paths, observation widths, condition slot and ordered theorem reports.'
