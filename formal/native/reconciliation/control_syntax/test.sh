#!/bin/sh
# Small C procedures for the control reader. The rows and the text of every
# refusal in cases.json were recorded with the previous reader.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/control_syntax
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cases=$here/cases.json
cd "$work"
fail() { echo "$1" >&2; exit 1; }

jq -c .texts "$cases" >texts
for mode in flat nested; do
    "$bin" "$mode" texts >out
    jq -cS . out >left
    jq -cS ".$mode" "$cases" >right
    cmp left right || fail "different $mode rows"
done

# check NAME EXPECTED ARGUMENT...: EXPECTED is ok, or the text of the refusal
check() {
    label=$1 expected=$2
    shift 2
    [ -s text ] || fail "missing $label"
    if "$bin" "$@" >out 2>err; then
        [ "$expected" = ok ] && [ "$(cat out)" = ok ] || fail "accepted $label"
    else
        [ "$?" = 1 ] && [ ! -s out ] && [ "$expected" != ok ] || fail "refused $label"
        [ -z "$expected" ] || [ "$(cat err)" = "$expected" ] || fail "wrong refusal of $label"
    fi
}
total=0
count() { jq ".$1 | length" "$cases"; }
n=0
size=$(count refused)
while [ "$n" -lt "$size" ]; do
    jq -c "[.refused[$n][1]]" "$cases" >text
    # The previous reader left no text for a procedure that ends too early.
    check "changed procedure $n" "$(jq -r ".refused[$n][2] // \"\"" "$cases")" "$(jq -r ".refused[$n][0]" "$cases")" text
    n=$((n + 1))
done
total=$((total + n))
n=0
size=$(count getter)
while [ "$n" -lt "$size" ]; do
    jq -j ".getter[$n][2]" "$cases" >text
    check "getter $n" "$(jq -r ".getter[$n][3] // \"ok\"" "$cases")" getter "$(jq -r ".getter[$n][0]" "$cases")" \
        "$(jq -r ".getter[$n][1]" "$cases")" text
    n=$((n + 1))
done
total=$((total + n))
n=0
size=$(count zeros)
while [ "$n" -lt "$size" ]; do
    jq -j ".zeros[$n][0]" "$cases" >text
    check "zero helper $n" "$(jq -r "if .zeros[$n][1] then \"ok\" else \"zero bit helper\" end" "$cases")" zeros text
    n=$((n + 1))
done
total=$((total + n))
[ "$total" = 28 ] || fail "ran $total cases"
printf '{' >text
check 'broken document' '' flat text
check 'unknown mode' '' other text
echo "3 procedures in two forms, $total changed or followed cases"
finished=yes
