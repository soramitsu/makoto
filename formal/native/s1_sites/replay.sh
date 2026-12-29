#!/bin/sh
# Recheck the release-independent table, live host and Gate lemmas.
# Only the objects in the checked data package are trusted inputs.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
s1=$root/formal/lean/audit/S1
work=$1 checked=$2 tmp=$3
tree=$work/proof
mkdir "$tree"
source_path() {
    case "$1" in
        CoreBytes) echo "$root/formal/native/windows/CoreBytes.lean";;
        CoreJson) echo "$s1/../NativeProof/CoreJson.lean";;
        Makoto.*) echo "$root/formal/lean/$(printf %s "$1" | tr . /).lean";;
        HostTable|HostObserved) echo "$work/$1.lean";;
        *) echo "$s1/$1.lean";;
    esac
}
while IFS= read -r name; do
    src=$(source_path "$name")
    cmp "$src" "$checked/$name.lean"
    test -f "$checked/$name.olean"
    # This parent is also part of the signatures. Recompile it locally.
    if [ "$name" != SchemaSyntax ]; then
        cp "$src" "$tree/$name.lean"
        ln -s "$checked/$name.olean" "$tree/$name.olean"
    fi
done <"$here/checked.txt"
"$S1_CALLS" theorems "$here/roots.txt" "$here/modules.txt" "$here/targets.txt" >"$tmp/audit"
cd "$tree"
mkdir Makoto
export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
verify() {
    rel=$(printf %s "$1" | tr . /)
    src=$(source_path "$1")
    cp "$src" "$rel.lean" || return 1
    echo "Checking $1"
    if ! lean -j1 -s131072 -M6800 -DwarningAsError=true -o "$rel.olean" "$rel.lean" >"$tmp/$1.log" 2>&1 ||
       ! leanchecker "$1" >>"$tmp/$1.log" 2>&1; then
        tail -c 3500 "$tmp/$1.log" >&2
        exit 1
    fi
    cmp "$rel.lean" "$src"
}
# At most two independent modules run together. Wait for both outcomes
# before starting another layer, even when a check fails.
while IFS= read -r layer; do
    # Split the trusted list of module names with globbing disabled.
    # shellcheck disable=SC2086
    set -- $layer
    while [ "$#" -gt 1 ]; do
        verify "$1" </dev/null &
        pid=$!
        failed=0
        verify "$2" </dev/null || failed=1
        wait "$pid" || failed=1
        test "$failed" = 0
        shift 2
    done
    if [ "$#" -eq 1 ]; then verify "$1" </dev/null; fi
done <"$here/layers.txt"
lean -j1 -s131072 -M6800 -DwarningAsError=true --stdin <"$tmp/audit"
while IFS= read -r name; do
    cmp "$(source_path "$name")" "$name.lean"
    cmp "$checked/$name.lean" "$name.lean"
done <"$here/checked.txt"
