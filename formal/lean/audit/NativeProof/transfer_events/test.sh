#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/transfer_events.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${TRANSFER_EVENTS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    TRANSFER_EVENTS=$work/target/debug/transfer_events
fi
history=$(cd "$1" && pwd -P)
inputs=("$history/table_cases.json" "$history/payload_owners.json")

# These are the original search decisions before any table writes.
printf '%s' '[null,null,null,0,null,null,null,null,null,null,null,null,null,null,null,0,1,2,3,4,null,2,3,0,null,1,0,0,null,null,0,0,0,0,null]' >"$work/answers"
"$TRANSFER_EVENTS" plans "${inputs[@]}" "$work/answers" >"$work/plans"
printf '%s\n' "92d5987c87e067fce293f4b66e5c17f9d912e9049f3ccb443e7587821bf77609  $work/plans" | shasum -a 256 -c -
sed 's/null/0/' "$work/answers" >"$work/bad"
rc=0
"$TRANSFER_EVENTS" plans "${inputs[@]}" "$work/bad" >"$work/out" 2>"$work/err" || rc=$?
test "$rc" -eq 1
test ! -s "$work/out"
echo 'Matched 35 transfer plans and rejected a hit in the initial empty bucket.'
