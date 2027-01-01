#!/bin/sh
# Compare `kamotsu learn --minimize` with the recordings in tests/.
#   check.sh KAMOTSU [PART ...]
#   check.sh --stage LEARN_MINIMIZE MAKOTOC [PART ...]
# KAMOTSU is an installed program with this command. The second form runs
# learn-minimize alone on Core that MAKOTOC wrote, which is quicker while
# the search changes. A PART is a function part_PART of tests/cases.sh, which
# describes the packages and where the recordings come from. Each recording has the
# standard output, the standard error, the exit status and the saved files of
# every case. A package that a search changed is a failure, and so is a case that
# computes for a minute or takes more than CASE_SECONDS (default 300).
set -eu
usage() { echo "usage: check.sh KAMOTSU [PART ...] | check.sh --stage LEARN_MINIMIZE MAKOTOC [PART ...]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
[ "$#" -ge 1 ] || usage
makotoc=
if [ "$1" = --stage ]; then
    [ "$#" -ge 3 ] || usage
    program=$(absolute "$2")
    makotoc=$(absolute "$3")
    shift 3
else
    program=$(absolute "$1")
    shift
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ "$#" = 0 ]; then
    set -- scalar big pools guides saves names rebound lists altered values kinds slow rows graphs trees walkthrough readme table interrupted
    [ -n "$makotoc" ] || set -- "$@" command usage
fi
[ -x "$program" ] || { echo "check.sh: no program $program" >&2; exit 2; }
top=$(mktemp -d "${TMPDIR:-/tmp}/makoto-minimize-check.XXXXXXXX")
trap 'rm -rf "$top"' EXIT
trap 'exit 1' HUP INT TERM
top=$(CDPATH='' cd "$top" && pwd -P)
mkdir "$top/temporary" "$top/cache"
export TMPDIR="$top/temporary" XDG_CACHE_HOME="$top/cache" LC_ALL=C
unset KAMOTSU_EVIDENCE_CACHE KAMOTSU_JOBS || :
umask 022
: > "$top/help"
[ -n "$makotoc" ] || { echo; "$program" --help; echo; } > "$top/help" 2>&1

# shellcheck source=toolchain/learn/minimize_command/tests/cases.sh
. "$here/tests/cases.sh"

# Only these lines come from the package command itself.
progress() { grep -v -e '"kind":"status"' -e '"kind":"witness-cache"' -e '^     Makotoc  ' -e '^     Kamotsu  ' || :; }
# A search takes turns with the process that measures. On a busy machine it
# waits far longer than it computes, so the two have separate limits.
limited() { (ulimit -t 60; exec perl -e 'alarm shift; exec @ARGV or exit 127' "${CASE_SECONDS:-300}" "$@"); }
# The same in a process group of its own, which a terminal would stop as one.
grouped() { ulimit -t 60; exec perl -e 'setpgrp; $SIG{INT} = "DEFAULT"; alarm shift; exec @ARGV or exit 127' "${CASE_SECONDS:-300}" "$@"; }

core() {
    [ -f "$top/core/$P" ] && return
    mkdir -p "$top/core" "$top/spare"
    rm -rf "${top:?}/spare/${P:?}"
    cp -R "$here/tests/packages/$P" "$top/spare/$P"
    "$makotoc" emit-core "$top/spare/$P" > "$top/core/$P" 2> "$top/core/$P.err" || { cat "$top/core/$P.err" >&2; exit 1; }
}

# search LIMIT WORD ... : run one search in $work, by the program that was named.
search() {
    how=$1
    shift
    if [ -n "$makotoc" ]; then
        printf '%s\0' "$@" > "$top/words"
        # These two are only passed through.
        sources=$(sed -n 's/^{"kind":"learn".*"input_sources":"\([^"]*\)".*/\1/p' "$wanted/$name.$form")
        review=$(sed -n 's/^{"kind":"learn".*"review_digest":"\([^"]*\)".*/\1/p' "$wanted/$name.$form")
        cd "$work" && "$how" "$program" "$top/core/$P" "$top/words" "${sources:--}" "${review:--}" "$form"
    else
        set -- learn "$@"
        [ "$form" = human ] || set -- --message-format json --package "$P" "$@"
        [ "$form" = json ] || set -- --package "$P" "$@"
        export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3
        cd "$work" && "$how" "$program" "$@"
    fi
}

# once FORM NAME WORD ... : run a case and write it as the recordings have it.
once() {
    form=$1 name=$2
    shift 2
    status=0
    [ -z "$makotoc" ] || core
    (search limited "$@") > "$top/out" 2> "$top/err" || status=$?
    {
        echo "@ case $name $form $status"
        cat "$top/out"
        echo "@ stderr"
        # A usage error ends with the whole help, which belongs to the package command.
        if [ "$status" = 2 ] && sed 1d "$top/err" | cmp -s - "$top/help"; then
            head -1 "$top/err"
            echo "@ help"
        else
            cat "$top/err"
        fi
        for file in "$work"/*.json; do
            case ${file##*/} in '*.json'|rows.json|good.json) continue ;; esac
            # shellcheck disable=SC2012
            echo "@ file ${file##*/} $(ls -ld "$file" | cut -c1-10)"
            [ ! -e "$file" ] || { cat "$file"; echo; }
        done
    } > "$found/$name.$form"
    count=$((count + 1))
    if [ -n "$makotoc" ]; then progress < "$wanted/$name.$form" > "$top/want"; else cat "$wanted/$name.$form" > "$top/want"; fi
    if ! cmp -s "$found/$name.$form" "$top/want"; then
        different=$((different + 1))
        echo "$part: $name ($form) differs"
        diff "$top/want" "$found/$name.$form" | cut -c1-400 | head -20 || :
    fi
}
# interrupted SIGNAL PROBES WORD ... : stop a search that saves when its file has
# three measurements, then resume it. whole.json has the same search of PROBES
# measurements without a stop, and this one has to end with the same file. SIGTERM
# goes to the named program alone, as from `kill`, and the others to all of them.
interrupted() {
    signal=$1 probes=$2 form=json name=whole why=''
    shift 2
    rm -f "${work:?}/stopped.json"
    [ -z "$makotoc" ] || core
    (search grouped "$@" --probes "$probes" --save stopped.json) > "$top/out" 2> "$top/err" &
    searching=$!
    while [ "$(rows "$work/stopped.json")" -lt 3 ] && kill -0 "$searching" 2>/dev/null; do sleep 1; done
    whom=-$searching
    [ "$signal" != TERM ] || whom=$searching
    kill -s "$signal" -- "$whom" 2>/dev/null || why="the search ended before SIG$signal"
    status=0
    wait "$searching" 2>/dev/null || status=$?
    [ "$status" -gt 128 ] || why=${why:-"the status after SIG$signal is $status"}
    # What it started has to end too, after the measurement in progress.
    waited=0
    while kill -0 -- "-$searching" 2>/dev/null && [ "$waited" -lt "${CASE_SECONDS:-300}" ]; do sleep 1; waited=$((waited + 1)); done
    if kill -0 -- "-$searching" 2>/dev/null; then why=${why:-"the search still runs after SIG$signal"}; kill -s KILL -- "-$searching"; fi
    # A program that is stopped cannot remove its temporary files.
    find "$top/temporary" -mindepth 1 -delete
    before=$(rows "$work/stopped.json")
    [ "$before" -ge 3 ] && [ "$before" -lt "$probes" ] || why=${why:-"$before measurements were saved"}
    sed -n '/^{"input"/p' "$work/stopped.json" | sed 's/,$//' > "$top/early"
    sed -n '/^{"input"/p' "$work/whole.json" | sed 's/,$//' | head -n "$before" | cmp -s - "$top/early" || why=${why:-"the saved measurements are not the first ones"}
    if [ -z "$why" ]; then
        (search limited "$@" --probes "$((probes - before))" --resume stopped.json --save stopped.json) > "$top/out" 2> "$top/err" || why="the rest failed: $(head -3 "$top/err")"
        cmp -s "$work/stopped.json" "$work/whole.json" || why=${why:-"the rest saved another search"}
    fi
    [ -z "$why" ] || { different=$((different + 1)); echo "$part: SIG$signal: $why"; }
    rm -f "${work:?}/stopped.json"
}
rows() { if [ -f "$1" ]; then grep -c '^{"input"' "$1" || :; else echo 0; fi; }
go() { once json "$@"; }
say() { once human "$@"; }
file() { printf %s "$2" > "$work/$1"; }
forget() { for file do rm -f "${work:?}/${file:?}"; done; }

failed=0
for part do
    recording=$here/tests/$part.txt
    [ -s "$recording" ] || { echo "check.sh: no recording $recording" >&2; exit 2; }
    work=$top/$part/work wanted=$top/$part/wanted found=$top/$part/found
    mkdir -p "$work" "$wanted" "$found"
    awk -v out="$wanted" '/^@ case /{ if (file) close(file); file = out "/" $3 "." $4 } { print > file }' "$recording"
    cp -R "$here"/tests/packages/* "$work/"
    count=0 different=0
    "part_$part"
    recorded=$(grep -c '^@ case ' "$recording")
    if [ "$count" != "$recorded" ]; then echo "$part: $recorded cases are recorded and $count ran"; different=$((different + 1)); fi
    for package in "$here"/tests/packages/*; do
        diff -r "$package" "$work/${package##*/}" > "$top/changes" || { echo "$part: a search changed ${package##*/}"; cat "$top/changes"; different=$((different + 1)); }
    done
    left=$(find "$top/temporary" -mindepth 1 | head -1)
    if [ -n "$left" ]; then echo "$part: $left was left behind"; different=$((different + 1)); fi
    if [ "$different" = 0 ]; then echo "$part: $count cases agree"; else echo "$part: $different differences in $count cases"; failed=1; fi
    rm -rf "${top:?}/${part:?}"
done
exit "$failed"
