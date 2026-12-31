#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE [ENGINE]]
# Compare the costs, the formulas and the refusals for 1,949 words with
# those of the Python program. SYMBOLIC_CIRCUIT, VECTOR_EVIDENCE and
# SAIL_MASKS name built programs. ENGINE is the output of
# ../pcode_effects/engine.sh. With it, the recorded p-code is translated
# again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE [ENGINE]]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool() {
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/../$1" "$tmp/$1.bin" >&2 || return 1
    echo "$tmp/$1.bin"
}
if [ "$#" = 1 ]; then bin=$(tool grouped_isa); else bin=$(absolute "$2"); fi
engine=
if [ "$#" -gt 2 ]; then engine=$(absolute "$3"); fi
circuits=${SYMBOLIC_CIRCUIT:-$(tool symbolic_circuit)}
evidence=${VECTOR_EVIDENCE:-$(tool vector_evidence)}
masks=${SAIL_MASKS:-$(tool sail_masks)}
. "$here/../isa_checks/observe.sh"
fixtures=$here/fixtures
cd "$tmp"
for name in code pcode; do gzip -dc "$fixtures/$name.gz" >"$name"; done
"$evidence" plan >plan
session() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" "$@"; }

"$bin" names code >words
test "$(digest words)" = 4dacc2da2929f77b36673241b8e5763b977df1c3479cbb20e4b5d28066d6c08e
"$bin" questions code >questions
if [ -n "$engine" ]; then
    sleigh questions found
    cmp pcode found
fi

# The costs of all words and the exact CNF of all 62 jobs.
session effects effects code plan pcode
sed -n 1p effects >costs
test "$(digest costs)" = 110d51a76eaea1200952a19197a7bddbc33ad76066bb22e89e045fcc37a890d3
jq -r '.jobs[][3]' plan >labels
i=1
while read -r label; do
    i=$((i+1))
    sed -n "${i}p" effects >graph
    "$circuits" expression vector graph >problem
    echo "$(digest problem)  $label"
done <labels >found
cmp "$fixtures/formulas" found

# The p-code of another word at the same place.
i=0
while read -r row; do
    at=$(jq ".[$i][0]" "$fixtures/edits.json")
    { sed "$((78+at))q" pcode; printf '%s\n' "$row"; sed "1,$((79+at))d" pcode; } >changed
    rm -f report
    session effects report code plan changed
    test "$(jq -r . report)" = "$(jq -r ".[$i][1]" "$fixtures/edits.json")"
    i=$((i+1))
done <"$fixtures/edits.pcode"
test "$i" = "$(jq length "$fixtures/edits.json")"

# The byte order that Sail gives to one EXT word.
jq -c '.[]' "$fixtures/extracts.json" >rows
while read -r row; do
    printf '%s\n' "$row" | jq -c '.[0]' >fields
    "$masks" ext fields >lanes
    jq -c '[[1024,.]]' lanes >shapes
    rm -f report
    session extracts report code shapes
    test "$(jq -c . report)" = "$(printf '%s\n' "$row" | jq -c '.[1]')"
done <rows

# Sums, strides and words whose p-code keeps the upper half.
"$bin" edited "$fixtures/requests.json" >found
test "$(grep -c '^I ' found)" = "$(wc -l <"$fixtures/requests.pcode" | tr -d ' ')"
{ sed 78q pcode; cat "$fixtures/requests.pcode"; } >rows
session controls answers "$fixtures/requests.json" plan rows
cmp "$fixtures/answers.json" answers
# Only equal operands in the same order share the gates of a quotient.
echo '[["divide"],["product",17767,4660],["swap",88,96]]' >requests
"$bin" graphs requests >graphs
sed -n 1p graphs >graph
"$circuits" words vector graph >outputs
test "$("$bin" bits outputs)" = '[true,false]'
sed -n 2p graphs >graph
"$circuits" words vector graph >outputs
test "$("$bin" bits outputs)" = '[true,82794220]'
test "$(sed -n 3p graphs)" = null

head -c 7811 code >short
code=0
"$bin" names short >found 2>errors || code=$?
test "$code" = 1
test ! -s found
{ head -c 8 code; printf '\377\377\377\377'; tail -c +13 code; } >changed
code=0
"$bin" names changed >found 2>errors || code=$?
test "$code" = 1
test "$(cat errors)" = 'incomplete decode'
echo "Matched 1,949 costs, 62 formulas and $i changed words."

# vector_isa.sh must not use another SLEIGH model or an engine without a record.
mkdir engine
printf 'another model' >engine/AARCH64.sla
printf '#!/bin/sh\n: >"%s/used"\n' "$tmp" >engine/translate
chmod +x engine/translate
unused() {
    for shell in sh bash; do
        command -v "$shell" >/dev/null || continue
        code=0
        env Z3="$z3" GROUPED_ISA="$bin" VECTOR_EVIDENCE="$evidence" SYMBOLIC_CIRCUIT="$circuits" VECTOR_TRIALS=true \
            "$shell" "$here/../vector_isa.sh" --controls --engine engine >partial 2>why || code=$?
        test "$code" = 1
        test ! -s partial
        grep -Fxq "$1" why
        test ! -e used
    done
}
unused 'no record of the SLEIGH engine'
printf '{"pypcode":"4.1.0","pspec":"%s","translate":"%s"}\n' \
    45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9 "$(digest engine/translate)" >engine/engine.json
unused 'different SLEIGH model'
finished=yes
