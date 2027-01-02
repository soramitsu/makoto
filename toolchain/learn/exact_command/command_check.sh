#!/bin/sh
# Compare `kamotsu learn` for the modules of a package with recorded runs.
#   command_check.sh [--learn PROGRAM] KAMOTSU [NAME ...]
# KAMOTSU is a complete program with `learn --minimize`, which needs the program
# learn-minimize beside its other parts. PROGRAM is learn-exact of
# package_build.sh. It gets the fits and evaluations. KAMOTSU handles the
# other commands and the refusals that precede exact learner selection.
# NAME is a file of recorded/ without its ending. The runs of a case follow
# each other in one package, which starts without a proof store:
#   first     the smallest cases, for a quick check
#   contract  declared targets, tables, arrays, records and labeled examples
#   large     integers of thousands of digits, and cuts next to 2^500
#   private   a private original without a contract, and preconditions
#   refused   what the command rejects, with the order of its checks
#   policy    examples that a policy requires, budgets and proof profiles
# Status, standard output, standard error and the names, modes and bytes of
# every written file are compared. The numbers of searches, of reused entries
# and of bytes of the proof store are not, since they describe the store and
# not the answer. `prove` reports acceptances as they finish, so only those
# status lines are sorted. The build and the replay base in the affine
# recording are bound to the selected toolchain below. Evidence is stored for
# one build. With --learn there are two, and `prove` searches again, so its
# words about cached evidence are then left out. Nothing may stay in the
# directory for temporary files.
#
# The answers are those of the Rust program of 24 December 2026, with one
# exception. It gave a table that it could not read to another learner, which
# checked the package before it refused. Here the table is read first, so the
# answer for missing.json has the same refusal without the messages about the
# package.
set -eu
# Match the recording host so the file and directory modes are reproducible.
umask 022
usage() { echo "usage: command_check.sh [--learn PROGRAM] KAMOTSU [NAME ...]" >&2; exit 2; }
whole() { echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
learn=
if [ "${1:-}" = --learn ]; then [ "$#" -ge 3 ] || usage; learn=$(whole "$2"); shift 2; fi
if [ "$#" -lt 1 ]; then usage; fi
program=$(whole "$1")
shift
if [ "$#" = 0 ]; then set -- first contract large private refused policy; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-existing.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'exit 1' HUP INT TERM
# The affine and affine-json recordings in large.txt came from a machine
# running four proof jobs. Both transcripts include the job count.
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME TMPDIR="$tmp/scratch" KAMOTSU_JOBS=4
mkdir "$tmp/home" "$tmp/scratch" "$tmp/stores"
# The words of a run have no pattern to expand.
set -f

# The counts of the proof store, each by its place, and the directory of the case.
again=
if [ -n "$learn" ]; then again=', cached evidence'; fi
masked() {
    sed -e "s|$at|@HERE@|g" \
        -e "s/\(accepted [^ ]* (portfolio\)$again; axioms: /\1; axioms: /" \
        -e 's/\(native witnesses for [^:]*: \)[0-9]* searches, \([0-9]* replays\), [0-9]* cache hits/\1- searches, \2, - cache hits/' \
        -e '/"kind":"witness-cache"/s/"bytes_read":[0-9]*/"bytes_read":-/' \
        -e '/"kind":"witness-cache"/s/"bytes_written":[0-9]*/"bytes_written":-/' \
        -e '/"kind":"witness-cache"/s/"cache_hits":[0-9]*/"cache_hits":-/' \
        -e '/"kind":"witness-cache"/s/"searches":[0-9]*/"searches":-/' "$1"
}

listed() { # DIRECTORY: its entries with their modes, without a build directory
    (cd "$1" && set +f && find . -name target -prune -o ! -name . -print | sort | while IFS= read -r path; do
        words=$(ls -ld "$path"); echo "$(printf '%.10s' "$words") ${path#./}"
    done)
}

total=0
failed=0
wrong() { failed=$((failed+1)); echo "FAIL $case run $number: $*"; }

# Both the human and JSON forms can report concurrently finished obligations
# in a different order. Preserve every other line, including its position.
order_acceptances() {
    accepted='^ *Saniwa  accepted |^[{]"component":"Saniwa","kind":"status","message":"accepted '
    grep -E "$accepted" "$1" > "$tmp/accepted" || [ "$?" = 1 ]
    if [ -s "$tmp/accepted" ]; then
        sort "$tmp/accepted" > "$tmp/sorted"
        awk -v pattern="$accepted" 'NR==FNR { lines[NR]=$0; next }
            $0 ~ pattern { $0=lines[++i] } { print }' "$tmp/sorted" "$1" > "$tmp/ordered"
        mv "$tmp/ordered" "$1"
    fi
}

one() { # the directory of a recorded run
    run=$1
    total=$((total+1))
    set --
    chosen=$program
    while IFS= read -r word; do
        set -- "$@" "$word"
        case $word in learn) if [ -n "$learn" ]; then chosen=$learn; fi ;; --minimize) chosen=$program ;; esac
    done < "$run/arguments"
    if [ -f "$run/dispatcher" ]; then chosen=$program; fi
    code=0
    (cd "$at/$(cat "$run/start")" && exec "$chosen" "$@") > "$tmp/out" 2> "$tmp/err" < /dev/null || code=$?
    want=$(cat "$run/status")
    if [ "$code" != "$want" ]; then wrong "status $code for $want"; head -n 12 "$tmp/err" | cut -c1-400; return; fi
    # A usage error is followed by the help text. Only its reason belongs here.
    if [ "$code" = 2 ]; then head -n 1 "$tmp/err" > "$tmp/line"; cp "$tmp/line" "$tmp/err"; fi
    for name in out err; do
        masked "$tmp/$name" > "$tmp/$name.have"
        masked "$run/std$name" > "$tmp/$name.want"
        if [ "${1:-}" = prove ] || [ "$*" = '--message-format json prove' ]; then
            for side in want have; do order_acceptances "$tmp/$name.$side"; done
        fi
        if ! cmp -s "$tmp/$name.want" "$tmp/$name.have"; then
            wrong "std$name differs"
            diff "$tmp/$name.want" "$tmp/$name.have" | head -n 10 | cut -c1-600
            return
        fi
    done
    if [ -f "$run/tree" ]; then
        made=$at/$(cat "$run/tree")
        if [ ! -s "$run/modes" ]; then
            if [ -e "$made" ] && [ "$code" != 0 ]; then
                # An earlier run can have written it.
                [ -e "$run/../kept" ] || { wrong "a refused run wrote files"; return; }
            fi
        else
            : > "$run/../kept"
            if [ ! -d "$made" ]; then wrong "no output"; return; fi
            listed "$made" > "$tmp/modes"
            sort -k 2 "$run/modes" > "$tmp/modes.want"
            sort -k 2 "$tmp/modes" > "$tmp/modes.have"
            if ! cmp -s "$tmp/modes.want" "$tmp/modes.have"; then
                wrong "the names or modes differ"; diff "$tmp/modes.want" "$tmp/modes.have" | head -n 10; return
            fi
            if ! diff -r -x target "$run/want" "$made" > "$tmp/difference"; then
                wrong "the files differ"; head -n 10 "$tmp/difference" | cut -c1-600; return
            fi
        fi
    fi
    remains=$(ls -A "$TMPDIR")
    if [ -n "$remains" ]; then wrong "temporary files remain: $remains"; (cd "$TMPDIR" && set +f && rm -rf ./*); fi
}

# The affine case proves the published package and compares its lock. Check
# the archived base against the original answer before changing the kernel
# identity. Keep the definition digest, ordered goals and prelude fixed.
base_digest() {
    record=$(sed "s/$archived_build/$1/" "$here/recorded/affine-base.json")
    if command -v sha256sum >/dev/null; then
        printf 'makoto.base.v1\000%s' "$record" | sha256sum
    else
        printf 'makoto.base.v1\000%s' "$record" | shasum -a 256
    fi | cut -c1-64
}
affine_recording() {
    archived_build=sha256:228d0f59d92afe1b171791bcbbeba5afa182d17915185871257eec8ddcebe732
    archived_base=sha256:b98bf880feb6c3ae48e2fa0ea3fce3a5cefa1a28caf9238092e8bd2012393225
    [ "sha256:$(base_digest "$archived_build")" = "$archived_base" ] ||
        { echo 'affine proof fixture does not reproduce the recorded replay base' >&2; exit 1; }
    version=$("$program" --version)
    build=$(printf '%s\n' "$version" | sed -n 's/^kamotsu .*build \(sha256:[0-9a-f]\{64\}\))$/\1/p')
    [ "${#build}" = 71 ] || { echo "unknown build in $version" >&2; exit 1; }
    base=sha256:$(base_digest "$build")
    [ "${#base}" = 71 ]
    sed -e "s/$archived_build/$build/g" -e "s/$archived_base/$base/g" "$here/recorded/large.txt" > "$tmp/large.txt"
}

for group do
    mkdir "$tmp/$group"
    recording=$here/recorded/$group.txt
    if [ "$group" = large ]; then affine_recording; recording=$tmp/large.txt; fi
    awk -v to="$tmp/$group" -f "$here/recorded.awk" "$recording"
    while IFS= read -r case <&3; do
        at=$tmp/$group/$case
        XDG_CACHE_HOME=$tmp/stores/$group-$case
        number=0
        for run in $(ls "$at/.runs" | grep -v kept); do one "$at/.runs/$run"; number=$((number+1)); done
    done 3< "$tmp/$group/cases"
    echo "$group: $total runs so far, $failed wrong"
done
if [ "$failed" != 0 ]; then echo "$failed of $total runs differ"; exit 1; fi
echo "$total of $total runs agree"
