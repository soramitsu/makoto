#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/plain-search.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${PLAIN_SEARCH:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    PLAIN_SEARCH=$work/target/debug/plain_search
fi
reject() {
    local rc=0 reason=$1
    shift
    "$PLAIN_SEARCH" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

# Check the harness and Fresh slab changes, then both address checks.
"$PLAIN_SEARCH" dispatch "$here/../table_cases.c" >"$work/driver"
"$PLAIN_SEARCH" fresh "$here/../arena_observe.c" >"$work/arena"
printf '%s\n' \
    "7ab03eacfd0960c281647befefb69aec5d966781b7027db2edeb62e2c1856258  $work/driver" \
    "2ed6edba595da98006b7b9b5a32b3dbc26f51fcbbeb43e8ffc17a6dea1f9c002  $work/arena" |
    shasum -a 256 -c -
printf '%s' '[[],[],[],[],[],[],[[24,384,1,1,0,97]],[[48,384,1,1,0,97]]]' >"$work/reads"
"$PLAIN_SEARCH" reuse-check "$work/reads"
sed 's/48,384/48,768/' "$work/reads" >"$work/bad"
reject 'missing reused address collision' reuse-check "$work/bad"
printf '%s' '[[["A",1,384,1],["F",1,384,1]],[["A",2,768,2]],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]' >"$work/calls"
"$PLAIN_SEARCH" fresh-check "$work/calls"
sed 's/2,768/2,384/' "$work/calls" >"$work/bad"
reject 'wrong fresh slot' fresh-check "$work/bad"
sed 's/1,384/1,0/' "$work/calls" >"$work/bad"
reject 'wrong fresh arena base' fresh-check "$work/bad"

printf '%s' ' /* plain observation */' >"$work/bad"
reject 'unexpected observer marker' insert "$work/bad" "$here/anchors.tsv"
reject 'missing or ambiguous plain search site' insert "$work/calls" "$here/anchors.tsv"
reject 'review plain test dispatch' dispatch "$work/calls"
reject 'review plain control site' controls "$work/calls"
reject 'review fresh slot allocation' fresh "$work/calls"
if [[ $# == 1 ]]; then
    "$PLAIN_SEARCH" insert "$1/process.c" "$here/anchors.tsv" >"$work/observed"
    "$PLAIN_SEARCH" controls "$work/observed" >"$work/changed"
    printf '%s\n' \
        "1b56f482bcf209a30d2fd9a89252e0ea8a43bfc697978baa971d1575eebe19cc  $work/observed" \
        "93f1bb39d4a3e07ef97709c03aec1c504e2aa2be2c7cda55e8be2798f0a9ae60  $work/changed" |
        shasum -a 256 -c -
fi
echo 'Checked both address layouts and rejected eight changed inputs.'
