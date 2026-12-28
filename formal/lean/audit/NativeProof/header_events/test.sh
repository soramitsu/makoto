#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/header_events.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${HEADER_EVENTS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    HEADER_EVENTS=$work/target/debug/header_events
fi
history=$(cd "$1" && pwd -P)
if [[ -z ${LOCAL_ORIGINS:-} ]]; then
    mkdir "$work/origins"
    cp -R "$here/../local_origins/"{Kamotsu.toml,src} "$work/origins/"
    "${KAMOTSU:-kamotsu}" --package "$work/origins" build >&2
    LOCAL_ORIGINS=$work/origins/target/debug/local_origins
fi
"$LOCAL_ORIGINS" search "$history/table_cases.json" >"$work/selections"
args=("$history/table_cases.json" "$history/payload_owners.json" "$history/arena.json")
"$HEADER_EVENTS" plans "${args[@]}" "$work/selections" >"$work/plans"
printf '%s\n' "858a9e445fc12387163b0bcc1b1484e9187b023e9d0898eda6453084a2c36721  $work/plans" | shasum -a 256 -c -
printf '[]' >"$work/missing"
rc=0
"$HEADER_EVENTS" plans "${args[@]}" "$work/missing" >"$work/out" 2>"$work/err" || rc=$?
test "$rc" -eq 1
test ! -s "$work/out"
echo 'Matched 35 header plans and rejected a missing selection history.'
