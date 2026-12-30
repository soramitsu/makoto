#!/bin/sh
# Replay recorded calls of a reader: semantics_cases.sh READER CASES [FILE...]
#
# A case has the arguments, the text of the files that they name and either
# the output or the refusal. The retired Python drivers gave both. A null
# refusal stands for an exception without a message of its own. Each FILE is
# there in every call under its own name.
set -eu
reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
cases=$(CDPATH='' cd -- "$(dirname "$2")" && pwd)/$(basename "$2")
shift 2
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/shared"
[ "$#" = 0 ] || cp "$@" "$tmp/shared/"
total=$(jq length "$cases")
n=0
while [ "$n" -lt "$total" ]; do
    rm -rf "$tmp/run"
    cp -R "$tmp/shared" "$tmp/run"
    cd "$tmp/run"
    jq -c --argjson i "$n" '.[$i]' "$cases" >../case
    for name in $(jq -r '.files | keys_unsorted[]' ../case); do
        mkdir -p "$(dirname "$name")"
        jq -j --arg name "$name" '.files[$name]' ../case >"$name"
    done
    eval "set -- $(jq -r '.args | @sh' ../case)"
    code=0
    "$reader" "$@" >../output 2>../reason || code=$?
    if jq -e 'has("output")' ../case >/dev/null; then
        jq -j .output ../case >../want
        test "$code" = 0 && cmp ../want ../output
    else
        jq -r '.refusal // empty' ../case >../want
        test "$code" = 1 && test ! -s ../output && { test ! -s ../want || cmp ../want ../reason; }
    fi || { echo "case $n of $cases differs" >&2; exit 1; }
    n=$((n+1))
done
test "$n" -gt 0
echo "Replayed $n recorded calls."
finished=yes
