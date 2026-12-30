#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/register_audit
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}

echo 'Lean (version 4.30.0, test)' >version
"$bin" version . >output
test "$(cat output)" = 'Lean (version 4.30.0, test)'
echo 'Lean (version 4.30.1, test)' >version
reject version .
echo 'Lean (version 4.30.0, test)' >version
echo '[{"sail":1,"generated":2},{"A":[],"B":["cell"],"C":[],"D":[],"E":[]}]' >projection
"$bin" bodies . >output
test "$(cat output)" = '{"generated":2,"sail":1}'
echo '[null]' >models
"$bin" changes . >output
test "$(cat output)" = '[{"generated":2,"sail":1},[null]]'
echo '[]' >controls
echo '{"a":"abc"}' >parts
printf null >probe
mkdir lean
: >vector_sail.c
: >vector_continuous.h
for name in RegisterBody RegisterBodyObserved RegisterBodyChecked RetailDecode; do
    echo "-- $name" >"$name.lean"
    : >"lean/$name.log"
    echo "$name" >>completed
done
"$bin" files . . >files
"$bin" complete . lean
"$bin" axioms . lean >output
jq -e '.[0] == "RegisterBody" and .[1] == "" and (.[2] | length) == 15' output >/dev/null
"$bin" report . >output
jq -e '.modules == 4 and .controls.semantic == [] and .cells.B == 1 and .probe == null and
    .sections_sha256.a == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"' output >/dev/null
reject controls . lean
cp completed good
echo 'RegisterBody' >>completed
reject complete . lean
sed 's/RetailDecode/RegisterBody/' good >completed
reject complete . lean
head -n 3 good >completed
reject complete . lean
mv good completed
rm lean/RegisterBody.log
reject complete . lean
echo '["extra",["one"],[],[]]' >controls
reject report .
reject controls . lean
echo '[]' >controls
echo '[{},{"A":[]}]' >projection
reject report .
echo 'Checked source packets, kernel completions, theorem names and report fields.'
