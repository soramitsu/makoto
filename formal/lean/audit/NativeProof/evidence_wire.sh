#!/usr/bin/env bash
# Discover the production schema once. Read every selected certificate
# through the native typed decoder and binding checks.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--controls] [--ofuda FILE ...]"; }
invalid() { usage >&2; exit 2; }
archives=()
controls=0
while (( $# )); do
    case $1 in
        --controls) controls=1; shift ;;
        --ofuda) [[ $# -ge 2 && -f $2 ]] || invalid
            archives+=("$(realpath "$2")"); shift 2 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
done
(( controls || ${#archives[@]} )) || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/evidence-wire.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${EVIDENCE_SCHEMA:-} ]]; then
    build evidence_schema
    EVIDENCE_SCHEMA="$work/evidence_schema/target/debug/evidence_schema"
fi
if [[ -z ${EVIDENCE_WIRE:-} ]]; then
    build evidence_wire
    EVIDENCE_WIRE="$work/evidence_wire/target/debug/evidence_wire"
fi
"$EVIDENCE_SCHEMA" schema "$root" "$here/evidence_schema" > "$work/schema"
"$EVIDENCE_SCHEMA" coverage "$root" "$here/evidence_schema" > "$work/coverage"
if (( controls )); then
    "$EVIDENCE_WIRE" controls "$work/schema" "$work/coverage" "$here/evidence_wire/edits.json"
fi
if (( ${#archives[@]} )); then
    for file in "${archives[@]}"; do
        name=${file##*/}
        stem=${name%.*}
        "$EVIDENCE_WIRE" archive "$work/schema" "$work/coverage" "$file" \
            "${file%/*}/${stem:-$name}.evidence" "$name"
    done
fi
