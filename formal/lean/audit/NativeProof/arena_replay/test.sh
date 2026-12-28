#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/arena_replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${ARENA_REPLAY:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    ARENA_REPLAY=$work/target/debug/arena_replay
fi
reject() {
    local rc=0 reason=$1
    shift
    "$ARENA_REPLAY" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

# A changed release must fail at the intended check.
printf '3' >"$work/choice"
printf '        free(p);' >"$work/source"
"$ARENA_REPLAY" release "$work/choice" "$work/source" >"$work/out"
printf '10\n        old_size -= 1; free(p);' >"$work/expected"
cmp "$work/out" "$work/expected"
cat "$work/source" "$work/source" >"$work/bad"
reject 'ambiguous arena release control' release "$work/choice" "$work/bad"
printf '1' >"$work/status"
printf 'release: extent == 48\n' >"$work/trace"
"$ARENA_REPLAY" response "$work/choice" "$work/trace" "$work/status"
printf '2' >"$work/choice"
reject 'missing alignment failure on release control at prefix 3' response "$work/choice" "$work/trace" "$work/status"
printf '[]' >"$work/empty"
printf '{"calls":[]}' >"$work/short"
reject 'wrong arena trace fields' portable "$work/empty" "$work/empty" "$work/short"
printf '{"calls":[],"cleanup":[]}' >"$work/short"
reject 'wrong arena prefix count' portable "$work/empty" "$work/empty" "$work/short"
printf '[[],[],null,[[]]]' >"$work/short"
reject 'wrong arena field groups' replay "$work/empty" "$work/empty" "$work/short"

if [[ $# == 1 ]]; then
    inputs=("$1/table_cases.json" "$1/payload_owners.json")
    test "$("$ARENA_REPLAY" addresses "${inputs[@]}" "$1/arena.json")" = 14
    # Replay three calls. The third grants a bucket containing an empty
    # key and value. These still occupy two distinct 24 byte cells.
    printf '%s' '[[[["A",1,384,1],["F",1,384,1]],[],[["A",2,384,48]]],[[3,[["F",2,384,48]]]],384,[[],[],[[384,"000000000000000000000000000000000000000000000000"],[408,"000000000000000000000000000000000000000000000000"]]]]' >"$work/ok"
    test "$("$ARENA_REPLAY" replay "${inputs[@]}" "$work/ok")" = 2
    sed 's/408,/384,/' "$work/ok" >"$work/bad"
    reject 'wrong arena field position' replay "${inputs[@]}" "$work/bad"
    sed 's/"F",2,384,48/"F",1,384,48/' "$work/ok" >"$work/bad"
    reject 'wrong arena event or serial' replay "${inputs[@]}" "$work/bad"
fi
echo 'Checked arena ledger and release diagnostics.'
