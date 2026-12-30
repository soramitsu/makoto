#!/bin/sh
# Prove one property of the scalar function that finishes a grouped batch.
# usage: check.sh access|result|selector DIRECTORY [--mutations]
# DIRECTORY holds the files image, batch and scalar, and in place one line
# with both addresses and the driver name. run.sh takes them from a pinned
# image. The report goes to standard output. Nothing here runs the code.
set -eu
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: check.sh access|result|selector DIRECTORY [--mutations]' >&2; exit 2; }
stop() { echo "$1" >&2; exit 1; }
test "$#" -ge 2 && test "$#" -le 3 || usage
suite=$1 from=$2 edits=0
if test "$#" = 3; then test "$3" = --mutations || usage; edits=1; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
z3=${Z3:-z3}
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
. "$here/tools.sh"
read -r start base kind <"$from/place"
scalar=${SCALAR_SUFFIX:-$(tool scalar_suffix)}
solved() {
    if sh "$here/../solver_terms/run.sh" "$z3" "$scalar" "$@" 2>"$dir/said"; then return; fi
    if test -s "$dir/said"; then cat "$dir/said" >&2; exit 1; fi
    stop 'incomplete scalar check'
}

# The text of the refusal of fragment N, or nothing if it is complete.
# vector_checks owns the registers of the straight code, and path_schedule
# decides which comparison each summand belongs to.
fragment() {
    state=$(cat "$1.state") || return 1
    if "$checks" selector <"$1.wire" >"$dir/bound" 2>"$dir/said"; then
        cmp -s "$1.replies" "$dir/bound" || { echo 'incomplete selector'; return; }
        if test "$state" = stopped; then echo 'incomplete selector'; return; fi
    else
        head -n 1 "$dir/said" | grep . || echo 'missing selector state'
        return
    fi
    summed "$1"
}

if test "$suite" = access; then
    if test "$edits" = 1; then
        paths=${VECTOR_PATHS:-$(tool vector_paths)}
        "$scalar" call "$start" "$from/batch" "$base" >"$dir/called"
        { cat "$from/scalar"; tail -c +1645 "$from/batch" | head -c 4; } >"$dir/code"
        "$paths" edits scalar "$dir/code" >"$dir/plan"
    else
        "$scalar" call "$start" "$from/batch" "$base" >"$dir/called"
        echo '[]' >"$dir/plan"
    fi
    solved access "$dir/found" "$from/scalar" "$base" "$start" "$dir/plan" "$kind"
    : >"$dir/checked"
    if test "$edits" = 1; then
        "$scalar" observed "$dir/found" >"$dir/rows"
        "$paths" rejections scalar "$dir/rows" >"$dir/checked"
    fi
    "$scalar" report "$from/image" "$from/batch" "$from/scalar" "$dir/found" "$dir/checked" >"$dir/report"
elif test "$suite" = result; then
    results=${SUFFIX_RESULTS:-$(tool suffix_results)}
    "$scalar" call "$start" "$from/batch" "$base" >"$dir/called"
    "$results" plan "$edits" "$from/scalar" >"$dir/plan"
    solved result "$dir/found" "$from/scalar" "$base" "$start" "$dir/plan" "$kind"
    "$results" report "$edits" "$dir/found" "$from/image" "$from/batch" "$from/scalar" >"$dir/report"
elif test "$suite" = selector; then
    checks=${VECTOR_CHECKS:-$(tool vector_checks)}
    schedule=${PATH_SCHEDULE:-$(tool path_schedule)}
    "$scalar" call "$start" "$from/batch" "$base" >"$dir/called"
    "$checks" selector-plan "$edits" "$from/scalar" >"$dir/plan"
    mkdir "$dir/parts"
    solved selector "$dir/parts" "$from/scalar" "$base" "$start" "$dir/plan" "$kind"
    text=$(fragment "$dir/parts/0")
    test -z "$text" || stop "$text"
    # Every edit must be refused. The reader checks each reason.
    for state in "$dir"/parts/*.state; do
        n=${state##*/}
        n=${n%.state}
        if test "$n" != 0; then fragment "$dir/parts/$n" >"$dir/parts/$n.text"; fi
    done
    "$scalar" selection "$dir/parts" "$dir/plan" >"$dir/found"
    "$checks" selector-report "$edits" "$dir/found" "$from/image" "$from/batch" "$from/scalar" >"$dir/report"
else usage; fi
"$scalar" pretty "$dir/report"
finished=yes
