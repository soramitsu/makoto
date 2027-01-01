#!/bin/sh
# Compare the models, sources and runs with what the command published before
# the port.
#   check.sh COMPILER MAKOTOC [NAME ...]
# COMPILER builds the programs. MAKOTOC is the checker of the published
# packages. Without names every request of cases/requests.txt is made.
# PROGRAMS=DIRECTORY uses the programs train, train_tests and shapes of that
# directory. RECORD=FILE writes the results instead of comparing them.
set -eu
[ "$#" -ge 2 ] || { echo "usage: check.sh COMPILER MAKOTOC [NAME ...]" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
full() { printf '%s/%s\n' "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)" "$(basename "$1")"; }
compiler=$(full "$1")
makotoc=$(full "$2")
shift 2
only=" $* "
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-structured.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp" LC_ALL=C
mkdir "$HOME" "$XDG_CACHE_HOME"
programs=${PROGRAMS:-}
if [ -z "$programs" ]; then
    programs=$tmp
    OPTIMIZE=${OPTIMIZE:--O0} sh "$here/build.sh" "$compiler" "$tmp/train" "$tmp/train_tests"
    OPTIMIZE=${OPTIMIZE:--O0} sh "$here/shape_build.sh" "$compiler" "$tmp/shapes"
fi
hash() {
    if command -v sha256sum > /dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64
}
# The core of a package, or its refusal. The last line says how many
# obligations were accepted.
core() {
    if ! "$makotoc" emit-core "$1" > "$2" 2> "$tmp/makotoc"; then cat "$tmp/makotoc" >&2; return 1; fi
    count=$(sed -n 's/.*accepted all \([0-9]*\) obligations.*/\1/p' "$tmp/makotoc")
    [ -n "$count" ]
}
failed=0 passed=0
wrong() { echo "$name: $1" >&2; failed=$((failed+1)); }

if [ "$only" = "  " ]; then
    "$programs/train_tests"
    core "$here/cases/layouts" "$tmp/layouts"
    mkdir "$tmp/rows"
    "$programs/shapes" "$tmp/layouts" "$tmp/rows"
fi
sh "$here/packages.sh" "$tmp/packages"
mkdir "$tmp/cores" "$tmp/work"
: > "$tmp/results"
grep -v '^#' "$here/cases/requests.txt" > "$tmp/requests"
while IFS='|' read -r name package rank options <&3; do
    case "$only" in "  "|*" $name "*) ;; *) continue ;; esac
    before=$failed
    from=$tmp/packages/$package
    old=$tmp/cores/$package
    if [ ! -f "$old" ]; then core "$from" "$old" || { wrong "the package is refused"; continue; }; fi
    cd "$from"
    got=0
    # The options have no spaces.
    # shellcheck disable=SC2086
    "$programs/train" show "$old" $options > "$tmp/show" 2> "$tmp/said" || got=$?
    if [ "$rank" = - ]; then
        if [ "$got" != 1 ] || [ -s "$tmp/show" ]; then wrong "is not refused"; fi
        if grep -q '^elsewhere' "$tmp/said"; then wrong "goes to another learner"; fi
        printf '%s refused %s\n' "$name" "$(cat "$tmp/said")" > "$tmp/lines"
    elif [ "$rank" = + ]; then
        if [ "$got" != 1 ] || [ "$(cat "$tmp/said")" != elsewhere ]; then wrong "does not go to the numeric learner"; fi
        printf '%s elsewhere\n' "$name" > "$tmp/lines"
    elif [ "$got" != 0 ]; then
        wrong "$(head -c 300 "$tmp/said")"
        continue
    else
        printf '%s models %s\n' "$name" "$(hash "$tmp/show")" > "$tmp/lines"
        sed -n "$((rank+1))p" "$tmp/show" > "$tmp/model"
        sed -n "s/^$name //p" "$here/cases/members.txt" > "$tmp/members"
        while IFS= read -r member; do
            grep -qF -- "$member" "$tmp/model" || wrong "the model has no $member"
        done < "$tmp/members"
        rm -rf "$tmp/work"
        mkdir "$tmp/work" "$tmp/work/src"
        cp Kamotsu.toml "$tmp/work/"
        cp src/* "$tmp/work/src/"
        module=$(printf '%s\n' "$options" | sed 's/.*--as \([a-z_0-9]*\)::.*/\1/')
        # shellcheck disable=SC2086
        "$programs/train" write "src/$module.mkt" "$tmp/work" "$rank" "$old" $options || { wrong "no source"; continue; }
        if [ "$name" = feat ]; then
            grep -Fxq '== small-graph-gather' "$tmp/show" || wrong "missing gather optimization"
            awk '/^== rows / { rows++; n = NF - 2 } END { exit !(rows == 1 && n == 64) }' "$tmp/show" ||
                wrong "expected 64 benchmark inputs"
            if [ ! -f "$tmp/work/second.mkt" ] || cmp -s "$tmp/work/plain.mkt" "$tmp/work/second.mkt"; then
                wrong "expected two different graph implementations"
            fi
        fi
        for form in plain second; do
            [ -f "$tmp/work/$form.mkt" ] || continue
            mv "$tmp/work/$form.mkt" "$tmp/work/src/$module.mkt"
            core "$tmp/work" "$tmp/new" || { wrong "the $form source is refused"; continue; }
            # shellcheck disable=SC2086
            "$programs/train" check "$tmp/new" "$rank" "$old" $options > "$tmp/run" || { wrong "the $form source runs differently"; continue; }
            printf '%s %s %s %s %s\n' "$name" "$form" "$(hash "$tmp/work/src/$module.mkt")" "$count" "$(cat "$tmp/run")" >> "$tmp/lines"
            if grep "^$name " "$here/cases/unseen.txt" > "$tmp/other"; then
                sh "$here/unseen.sh" "$name" > "$tmp/graphs"
                # shellcheck disable=SC2086
                "$programs/train" other "$tmp/graphs" "$tmp/new" $options | sed "s/^/$name /" > "$tmp/run"
                diff "$tmp/other" "$tmp/run" >&2 || wrong "the $form source has other results for unseen graphs"
            fi
            grep "^$name " "$here/cases/deep.txt" > "$tmp/deep" || true
            while read -r _ depth leaf top right expected; do
                # shellcheck disable=SC2086
                said=$("$programs/train" deep "$depth" "$leaf" "$top" "$right" "$tmp/new" $options) || said=
                [ "$said" = "$expected" ] || wrong "$form returns $said for a tree of depth $depth"
            done < "$tmp/deep"
        done
        if [ "$name" = lg ]; then
            # shellcheck disable=SC2086
            "$programs/train" wrong "$old" $options > "$tmp/run" || wrong "other rows are not refused"
            printf '%s\n%s\n' 'generated output lengths disagree with the teacher' 'emitted code disagrees with structured predictions' | cmp -s - "$tmp/run" || wrong "says $(cat "$tmp/run")"
        fi
    fi
    cat "$tmp/lines" >> "$tmp/results"
    if [ -z "${RECORD:-}" ]; then
        grep "^$name " "$here/cases/recorded.txt" > "$tmp/expected" || true
        diff "$tmp/expected" "$tmp/lines" >&2 || wrong "other results"
    fi
    if [ "$failed" = "$before" ]; then passed=$((passed+1)); fi
done 3< "$tmp/requests"
if [ -n "${RECORD:-}" ]; then cp "$tmp/results" "$RECORD"; fi
echo "Structured models: $passed requests passed, $failed differences"
[ "$failed" = 0 ]
