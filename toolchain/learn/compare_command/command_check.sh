#!/bin/sh
# Check `kamotsu learn --compare` and the checks of its proofs against
# recorded answers.
#   command_check.sh KAMOTSU [GROUP ...]
# KAMOTSU is the package program with the programs that it starts beside it, or
# bin/learn-compare of package_build.sh. That one has only `learn`, so the
# `kamotsu` beside it runs the eleven `test` commands of the recordings.
# recorded/GROUP.txt has the packages, the commands and what kamotsu at
# revision 48cecfbf answered: the status, both outputs and every file that it
# wrote.
#   modes      equivalence_modes.rs: each method, changed proofs, and partial
#              observations
#   state      the tests of semantic_state.rs without a search
#   refine     refinement.rs and refine_policy.rs
#   contracts  refine_contracts.rs
#   examples   the examples of this repository that compare two functions
#   finite     finite sets of graphs and trees, and failing allocations
#   options    options, and saved proofs that were changed
#   trained    the proofs in the records of models that the reference trained:
#              replays, and changed records
# Everything is compared whole, except for the numbers in the line that counts
# the searches and the reused entries of the proof store.
set -eu
if [ "$#" -lt 1 ]; then echo "usage: command_check.sh KAMOTSU [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
shift
other=$program
case ${program##*/} in learn-compare)
    other=$(dirname "$program")/kamotsu
    [ -x "$other" ] || { echo "command_check.sh: learn-compare has only learn, and there is no kamotsu beside it" >&2; exit 2; } ;;
esac
if [ "$#" = 0 ]; then set -- modes state refine contracts examples finite options trained; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
export LC_ALL=C XDG_CACHE_HOME="$tmp/cache"
work=$tmp/work
total=0 failed=0
tell() { if [ "$wrong" = 0 ]; then wrong=1; failed=$((failed+1)); echo "$group, run $at: $(tr '\n' ' ' < "$part/$at.args" | cut -c1-300)"; fi; echo "  $*"; }
shown() { sed -e "s|$work|@W|g" -e 's/\(native witnesses for [^ ]*:\).*/\1 @/' "$1"; }
compare() { # WHAT WANTED FOUND
    if ! cmp -s "$2" "$3"; then tell "another $1"; diff "$2" "$3" | head -c 1500 || true; fi
}
perform() {
    at=$1 wrong=0
    total=$((total+1))
    set --
    while IFS= read -r word; do
        case $word in @W*) word=$work${word#@W} ;; esac
        set -- "$@" "$word"
    done < "$part/$at.args"
    runner=$program
    [ "$1" = learn ] || runner=$other
    code=0
    out=$tmp/out err=$tmp/err
    (cd "$work/$(cat "$part/$at.in")" && "$runner" "$@") > "$out" 2> "$err" < /dev/null || code=$?
    [ "$code" = "$(cat "$part/$at.status")" ] || tell "exit $code, not $(cat "$part/$at.status")"
    shown "$out" > "$tmp/shown"
    compare "standard output" "$part/$at.out" "$tmp/shown"
    shown "$err" > "$tmp/shown"
    compare "standard error" "$part/$at.err" "$tmp/shown"
}
# After each run the work directory has the expected files and no others.
listed() { (cd "$work" && find . -type f | LC_ALL=C sort); }
settle() {
    [ "$total" -gt 0 ] && [ -n "$at" ] || return 0
    listed > "$tmp/found"
    sort "$tmp/known" > "$tmp/wanted"
    compare "set of files" "$tmp/wanted" "$tmp/found"
}
known() { grep -Fxv "./$1" "$tmp/known" > "$tmp/others" || [ "$?" = 1 ]; if [ "$#" = 2 ]; then echo "./$1" >> "$tmp/others"; fi; mv "$tmp/others" "$tmp/known"; }
for group do
    [ -f "$here/recorded/$group.txt" ] || { echo "command_check.sh: unknown group $group" >&2; exit 2; }
    part=$tmp/$group at='' wrong=0
    mkdir "$part"
    awk -v dir="$part" -f "$here/recorded.awk" "$here/recorded/$group.txt"
    rm -rf "$work"; mkdir "$work"; : > "$tmp/known"
    ran=
    while read -r key first path; do
        case $key in keep|none) ;; *) if [ -n "$ran" ]; then settle; ran=; fi ;; esac
        case $key in
        clear) rm -rf "$work"; mkdir "$work"; : > "$tmp/known" ;;
        put) mkdir -p "$work/$(dirname "$path")"; cp "$part/$first" "$work/$path"; known "$path" here ;;
        drop)
            rm -rf "${work:?}/$first"
            known "$first"
            # A directory that has become empty goes too. `empty` makes it again.
            above=$(dirname "$first")
            while [ "$above" != . ] && rmdir "$work/$above" 2>/dev/null; do above=$(dirname "$above"); done ;;
        empty) mkdir -p "$work/$first" ;;
        run) perform "$first"; ran=yes ;;
        keep)
            known "$path" here
            case $first in =*) want=$work/${first#=} ;; *) want=$part/$first ;; esac
            if [ -f "$work/$path" ]; then compare "$path" "$want" "$work/$path"; fi ;;
        none) ;;
        *) echo "command_check.sh: bad plan $key" >&2; exit 1 ;;
        esac
    done < "$part/plan"
    if [ -n "$ran" ]; then settle; fi
done
echo "$((total-failed)) of $total runs as recorded"
[ "$failed" = 0 ]
