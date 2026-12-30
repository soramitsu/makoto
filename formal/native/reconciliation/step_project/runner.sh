#!/bin/sh
# Shared by the independent instruction replay and the integrated runner.
# The caller supplies a private build tree or its own freshly linked executable.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$cache/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$cache/$1/"
    "${KAMOTSU:-kamotsu}" --package "$cache/$1" build >&2
    echo "$cache/$1/target/debug/$1"
}
project=${STEP_PROJECT:-$(build step_project)}
case "$1" in
    compile)
        lean=$(CDPATH='' cd -- "$2" && pwd -P)
        out=$(CDPATH='' cd -- "$3" && pwd -P)
        sources=$4
        "$project" runner "$sources" "$out" >"$cache/native"
        (
            cd "$out" || exit 1
            export LEAN_PATH="$PWD" PATH="$lean:$PATH"
            set --
            while IFS= read -r name; do
                "$lean/lean" -j1 -s65536 -c "$name.c" "$name.lean" </dev/null >/dev/null
                set -- "$@" "$name.c"
            done <"$cache/native"
            "$lean/leanc" -O3 -o check-steps "$@"
        )
        "$project" runner "$sources" "$out" >"$cache/again"
        cmp "$cache/native" "$cache/again"
        exit 0 ;;
    execute|mutations|history) ;;
    *) exit 2 ;;
esac
checks=${STEP_CONTROLS:-$(build step_controls)}
history() {
    "$checks" recording "$run"
}
mode=$1
prog=$2
run=$3
work=$4
if [ "$mode" = history ]; then history; exit 0; fi
if [ "$mode" = execute ]; then
    "$project" boot "$work/boot" >/dev/null
    history >"$work/schedule"
    "$prog" "$work/boot" "$run/instructions.bin" "$work/schedule" "$work/result" >"$work/observed"
    wc -c <"$run/instructions.bin" | tr -d '[:space:]' >"$work/extent"
    "$checks" publication "$work/observed" "$work/extent" "$work/result" "$work/expected" \
        "$work/schedule" >"$work/execution"
fi
dd if="$run/instructions.bin" of="$cache/prefix" bs=65536 count=1 2>/dev/null
"$checks" damaged "$cache/prefix" >"$cache/cases"
count=$(wc -l <"$cache/cases")
i=0
while IFS="$(printf '\t')" read -r label index reason hex; do
    test -n "$label" && test -n "$index" && test -n "$reason" || exit 1
    printf '%s' "$hex" >"$cache/hex"
    "$project" damaged "$cache/hex" >"$cache/input"
    status=0
    "$prog" "$work/boot" "$cache/input" "$work/schedule" "$cache/unexpected" \
        >"$cache/stdout" 2>"$cache/stderr" </dev/null || status=$?
    # A signal is a failed observation, even if it printed the expected text.
    if [ "$status" -gt 128 ]; then status=$((128-status)); fi
    published=false
    if [ -e "$cache/unexpected" ] || [ -L "$cache/unexpected" ]; then published=true; fi
    jq -cn --argjson code "$status" --rawfile reason "$cache/stderr" --argjson written "$published" \
        '[$code,$reason,$written]' >>"$cache/observations"
    jq -cs . "$cache/observations" >"$cache/results"
    i=$((i+1))
    if [ "$i" -lt "$count" ]; then
        "$checks" pending "$cache/prefix" "$cache/results" >/dev/null
    fi
done <"$cache/cases"
"$checks" verdicts "$cache/prefix" "$cache/results" >"$work/controls"
