#!/bin/sh
# Automatic dispatch and explicit versions must issue identical evidence.
set -eu
export LC_ALL=C
d=$1
p=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selected.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
refuse() {
    expected=$1
    shift
    rc=0
    "$d" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ] || [ -s "$work/out" ]; then
        echo "Expected $expected and no output from $*" >&2
        exit 1
    fi
}
exercise() {
    root=$pins/$1
    pin=$root.pin
    wire=$work/$1
    "$p" lock "$root" > "$work/lock"
    "$d" selection-lock-v1 "$pin" | cmp - "$work/lock"
    "$d" "issue-$2" "$root" "$pin" > "$work/explicit"
    "$d" issue-selected-v1 "$root" "$pin" > "$wire"
    cmp "$work/explicit" "$wire"
    "$d" source-selected-v1 "$root" "$pin" "$wire" > "$work/summary"
    "$d" "source-$2" "$root" "$pin" "$wire" | cmp - "$work/summary"
    for action in build build-checked; do
        "$d" source-selected-v1 "$root" "$pin" "$wire" "--$action" > "$work/checked"
        test -s "$work/checked"
        "$p" "$action-locked" "$root" "$work/lock" | cmp - "$work/checked"
    done
    sed '1d' "$wire" > "$work/short"
    refuse 1 source-selected-v1 "$root" "$pin" "$work/short" --build
    refuse 1 issue-selected-v1 "$root" "$pins/$3.pin"
    refuse 2 issue-selected-v1 "$root" "$pin" --build
    refuse 2 source-selected-v1 "$root" "$pin"
    refuse 2 source-selected-v1 "$root" "$pin" "$wire" --unchecked
    sed 's/ sha256:/  sha256:/' "$pin" > "$work/invalid"
    refuse 1 selection-lock-v1 "$work/invalid"
    refuse 1 issue-selected-v1 "$root" "$work/invalid"
    refuse 1 source-selected-v1 "$root" "$work/invalid" "$wire" --build-checked
}
exercise aead selections-v1 clauses
exercise clauses model-selections-v9 aead
refuse 1 source-selected-v1 "$pins/aead" "$pins/aead.pin" "$work/clauses" --build
refuse 1 source-selected-v1 "$pins/clauses" "$pins/clauses.pin" "$work/aead" --build-checked
echo 'Archive and model pins selected identical receipts and locked outputs. Crossed and malformed inputs were refused.'
