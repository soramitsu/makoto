#!/bin/sh
# Exported archives are inputs for an audit, including open claims.
set -eu
export LC_ALL=C
d=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-export.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
refuse() {
    want=$1
    shift
    rc=0
    "$d" export-model-v1 "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$want" ] || [ -s "$work/out" ]; then
        echo "Expected $want and no archive from $*" >&2
        exit 1
    fi
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1" | cut -d' ' -f1
    else shasum -a 256 < "$1" | cut -d' ' -f1
    fi
}
check() {
    root=$1
    pin=$2
    "$d" export-model-v1 "$root" "$pin" --ordinary > "$work/ordinary"
    "$d" export-model-v1 "$root" "$pin" --published > "$work/published"
    test "sha256:$(digest "$work/ordinary")" = "$(cut -d' ' -f4 "$pin")"
    test "sha256:$(digest "$work/published")" = "$(cut -d' ' -f5 "$pin")"
    for index in 3 4 5; do
        awk -v i="$index" '{ $i="sha256:0000000000000000000000000000000000000000000000000000000000000000"; print }' "$pin" > "$work/wrong"
        refuse 1 "$root" "$work/wrong" --ordinary
        refuse 1 "$root" "$work/wrong" --published
    done
    refuse 2 "$root" "$pin"
    refuse 2 "$root" "$pin" --build
    refuse 2 "$root" "$pin" --ordinary --build-checked
    refuse 1 "$root" "$pins/aead.pin" --published
}
check "$pins/clauses" "$pins/clauses.pin"
cmp "$work/ordinary" "$work/published"
check "$pins/observations" "$pins/observations.pin"
if cmp -s "$work/ordinary" "$work/published"; then exit 1; fi
echo 'Matched both pinned model archives and rejected changes to every digest.'
