#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE]
# Follow the thunk, the assertion path and the shared counter in a modeled
# image, and compare every observation with the Python analysis. The image
# has the original words at all sites outside the batch.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${2:-$tmp/runtime_observer}
case $bin in /*) ;; *) bin=$PWD/$bin ;; esac
if [ "$#" = 1 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
for name in "$here"/fixtures/*.gz "$here"/../relocation/fixtures/image.gz "$here"/../relocation/fixtures/instructions.gz; do
    gzip -dc "$name" >"$tmp/$(basename "$name" .gz)"
done
cp "$here"/fixtures/*.json* "$tmp"
cd "$tmp"
observe() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" "$@"; }

observe regions sites image
observe faults faults image
cat sites faults | cmp - regions.jsonl
observe assertion replayed image steps.json replays.json
jq -c . replayed >left
jq -c . assertion.json | cmp left -
observe decoded rows image plan.json
jq -Sc . rows >left
jq -Sc . instructions | cmp left -

observe extension report image plan.json translations
jq -c '{costs}' report | cmp - costs.json
jq -c '.graph[:1]' report >left
jq -c . graph.json | cmp left -
jq -Sc .rejected report >left
jq -Sc .rejected "$here/../relocation/fixtures/observed.json" | cmp left -
"$bin" words image plan.json >requests
test "$(wc -l <requests)" -eq 97

# Each refused edit has the reason that the Python analysis gave.
jq -c '.regions[], (.counter[] | . + ["counter"])' edits.json >edits
while read -r row; do
    printf '%s\n' "$row" | jq -c '.[:2]' >edit
    "$bin" patch image edit >changed
    rm -f report
    case $row in
        *'"counter"]') observe extension report changed plan.json translations ;;
        *) observe regions report changed ;;
    esac
    printf '%s\n' "$row" | jq -c '.[2]' >right
    jq -c . report | cmp - right
done <edits

refuse() {
    code=0
    observe "$@" 2>reason || code=$?
    test "$code" = 1
    test ! -e refused
}
head -c 13864 image >short
observe regions report2 short
test "$(cat report2)" = '"incomplete disassembly"'
refuse assertion refused image plan.json replays.json
refuse extension refused image steps.json translations
head -n 90 translations >few
refuse extension refused image plan.json few
echo 'runtime observer: ok'
finished=yes
