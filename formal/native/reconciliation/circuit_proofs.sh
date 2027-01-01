#!/bin/sh
# usage: circuit_proofs.sh PROFILE GRAPHS LABELS PROOF RECEIPTS [CADICAL]
# Regenerate the CNF of each proposition graph, one for each line of
# GRAPHS, and check a refutation of exactly its bytes in the directory
# PROOF under the name on the same line of LABELS. With CADICAL the
# directory is new and gets the refutations. RECEIPTS becomes one JSON
# object with the digests of the formula and the refutation for each name.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
if [ "$#" != 5 ] && [ "$#" != 6 ]; then
    echo 'usage: circuit_proofs.sh PROFILE GRAPHS LABELS PROOF RECEIPTS [CADICAL]' >&2
    exit 2
fi
profile=$1 graphs=$2 labels=$3 proof=$4 receipts=$5 cadical=${6:-}
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/circuit-proofs.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"
fail() { echo "$1" >&2; exit 1; }
tool() {
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/${1##*/}" >&2 || return 1
    echo "$dir/${1##*/}"
}
PATH_CONTROLS=${PATH_CONTROLS:-$(tool path_controls)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(tool ../rup_check)}
circuits=${SYMBOLIC_CIRCUIT:-$(tool symbolic_circuit)}
if [ -z "${PATH_ENTER:-}" ]; then
    PATH_ENTER=$dir/enter
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$PATH_ENTER"
fi
export PATH_CONTROLS PATH_ENTER MAKOTO_RUP_CHECK
count=$(wc -l <"$labels" | tr -d ' ')
[ "$count" -gt 0 ] && [ "$(wc -l <"$graphs" | tr -d ' ')" = "$count" ] || fail 'incomplete instruction comparison'
if [ -n "$cadical" ]; then mkdir "$proof"; fi
if [ ! -d "$proof" ] || [ -h "$proof" ]; then fail 'invalid proof directory'; fi
set --
: >"$dir/receipts"
i=1
while [ "$i" -le "$count" ]; do
    label=$(sed -n "${i}p" "$labels")
    sed -n "${i}p" "$graphs" >"$dir/graph"
    ask_checker "$circuits" expression "$profile" "$dir/graph" >"$dir/problem"
    if [ -n "$cadical" ]; then
        sh "$here/path_evidence.sh" --problem "$dir/problem" --timeout 600 --produce "$proof/$label" \
            --cadical "$cadical" >"$dir/receipt"
    else
        sh "$here/path_evidence.sh" --problem "$dir/problem" --timeout 600 --replay "$proof/$label" >"$dir/receipt"
    fi
    [ -s "$dir/receipt" ] || fail 'invalid Core inputs'
    jq -c --arg label "$label" '{($label): .}' "$dir/receipt" >>"$dir/receipts"
    set -- "$@" "$label"
    i=$((i+1))
done
# Nothing else may be in the directory. No name has a blank.
# shellcheck disable=SC2046
ask_checker "$PATH_CONTROLS" inventory "$proof" $(printf '%s\n' "$@" | LC_ALL=C sort) >/dev/null || fail 'unexpected proof data'
jq -cs add "$dir/receipts" >"$receipts"
finished=yes
