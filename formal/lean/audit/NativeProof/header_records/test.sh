#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/header_records.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${HEADER_RECORDS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    HEADER_RECORDS=$work/target/debug/header_records
fi
reject() {
    local rc=0 reason=$1
    shift
    "$HEADER_RECORDS" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

"$HEADER_RECORDS" caller "$here/../table_cases.c" "$here/harness.json" >"$work/driver"
"$HEADER_RECORDS" dispatch "$work/driver" >"$work/changed"
printf '%s\n' \
    "c577f43031afd9314c5c421ba5684a814050e3a879dcfe2da4bff2b8cae5b9fe  $work/driver" \
    "bf6b480464117b96ab564569c74dd351d75cf7fbf7cb97530ab7635c4e001a86  $work/changed" |
    shasum -a 256 -c -
reject 'duplicate header instrumentation' caller "$work/driver" "$here/harness.json"
reject 'missing or ambiguous header site' program "$here/../table_cases.c" "$here/writes.json"
reject 'review header control site' variants "$here/../table_cases.c" "$here/writes.json"

# S precedes the update, and a free advances the clock even if the
# next operation is the only header write in the row.
printf 'B 1 1 384 %0192d\n' 0 >"$work/first"
reject 'incomplete header trace' parse "$work/first"
reject 'incomplete table log' markers "$work/first"
{ cat "$work/first"; printf 'W 1 1 0 384 1 0\n'; } >"$work/bad"
reject 'header write outside update' parse "$work/bad"
{ cat "$work/first"; printf 'F 1 1 0 384 48 8\n'; } >"$work/bad"
reject 'release before search' parse "$work/bad"
{ cat "$work/first"; printf 'S 1 1\nF 1 1 0 384 48 8\nW 1 1 0 384 1 0\n'; } >"$work/bad"
reject 'allocation clock went backwards' parse "$work/bad"
if [[ $# == 1 ]]; then
    export HEADER_RECORDS
    python3 -B "$here/../arena_capture.py" --history "$1" --stage-local "$work/c"
    cmp "$work/driver" "$work/c/table_cases.c"
    "$HEADER_RECORDS" variants "$work/c/process.c" "$here/writes.json" >"$work/variants"
    printf '%s\n' \
        "2bee2cf12952c3f2e57a590bb54c702ea75bf5070def9e187bb4cb40f8ac7fda  $work/c/process.c" \
        "4aa8d5b6cb49f5dd2674efbfb8770657273713e9be6e02d9d539bfbea80a52a2  $work/variants" |
        shasum -a 256 -c -
fi
echo 'Checked header hooks and eight refusals.'
