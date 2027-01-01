#!/bin/sh
# Pass the trusted nonlocal imports as an explicit basis. s1_calls
# resolves the transitive closure and ignores unused basis entries.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
s1=$root/formal/lean/audit/S1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
while IFS= read -r name; do
    case "$name" in
        CoreBytes) file=$root/formal/native/windows/CoreBytes.lean;;
        CoreJson) file=$s1/../NativeProof/CoreJson.lean;;
        Makoto.*|audit.NativeProof.*) file=$root/formal/lean/$(printf %s "$name" | tr . /).lean;;
        *) echo "Unexpected shared module $name" >&2; exit 1;;
    esac
    printf '%s\000' "$name"
    cat "$file"
    printf '\000'
done <"$here/shared" >"$tmp/basis"
if [ "${1:-}" = --basis ]; then cat "$tmp/basis"; exit; fi
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(sh "$s1/service_build.sh" s1_calls "$tmp"); fi
# Match the original last-in, first-out root visitation.
roots=''
case "${1:-}" in
    --goals)
        while IFS= read -r layer; do
            for name in $layer; do
                case "$name" in DataGoal*|DataBytes) roots="$name $roots";; esac
            done
        done <"$here/../raw_runs/goals.plan";;
    --roots)
        shift
        for name in "$@"; do roots="$name $roots"; done;;
    --host|'')
        while IFS= read -r name; do roots="$name $roots"; done <"$here/modules"
        if [ "${1:-}" = --host ]; then
            host=HostDispatch
            while IFS= read -r name; do host="$name $host"; done <"$here/../s1_comparison/host/support"
            roots="$host $roots"
        fi;;
    *) echo 'Unknown source selection' >&2; exit 2;;
esac
printf '%s' "$roots" >"$tmp/roots"
"$S1_CALLS" sources-file "$tmp/roots" "$tmp/basis" "$s1"
