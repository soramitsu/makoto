#!/bin/sh
# Inputs are a staged Makoto job, the new Lean directory, and a trusted
# checked package cache. Only modules named by release-parents are reused.
set -eu
set -f
job=$1 tree=$2 checked=$3
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
s1=$(dirname "$here")
root=$(CDPATH='' cd -- "$s1/../../../.." && pwd)
calls=$S1_CALLS
claims=$S1_CLAIMS_DRIVER
source_path() {
    case "$1" in
        CoreBytes) echo "$root/formal/native/windows/CoreBytes.lean";;
        CoreJson) echo "$s1/../NativeProof/CoreJson.lean";;
        Makoto.*) echo "$root/formal/lean/$(printf %s "$1" | tr . /).lean";;
        *) echo "$s1/$1.lean";;
    esac
}
wire() {
    printf '%s\000' "$1"
    cat "$2"
    printf '\000'
}
# The job writer checks each support and generated module name before
# exposing it to the filesystem. Read the module list in proof order.
modules=$(cat "$job/modules")
support=$(cat "$job/support")
for name in $support; do cp "$s1/$name.lean" "$job/$name.lean"; done
mkdir "$tree"
mkdir "$tree/MakotoPkg"
for name in $modules; do
    cp "$job/$name.lean" "$tree/$name.lean"
    wire "$name" "$tree/$name.lean"
done >"$job/fresh"
cp "$job/Defs.lean" "$tree/MakotoPkg/Defs.lean"
wire MakotoPkg.Defs "$job/Defs.lean" >>"$job/fresh"
while IFS= read -r name; do
    wire "$name" "$(source_path "$name")"
done <"$here/parents.txt" >"$job/available"
"$calls" release-parents "$job/fresh" "$job/available" "$job/extra" >"$job/reuse.json"
"$claims" job-parents "$job/reuse.json" >"$job/reuse"
while IFS= read -r name; do
    grep -Fxq "$name" "$here/parents.txt"
    rel=$(printf %s "$name" | tr . /)
    mkdir -p "$(dirname "$tree/$rel")"
    cp "$(source_path "$name")" "$tree/$rel.lean"
    cmp "$checked/$rel.lean" "$tree/$rel.lean"
    test -f "$checked/$rel.olean"
    ln -s "$checked/$rel.olean" "$tree/$rel.olean"
done <"$job/reuse"
while IFS= read -r name; do
    wire "$name" "$(source_path "$name")"
done <"$here/parents.txt" >"$job/after"
cmp "$job/available" "$job/after"
"$calls" theorems "$job/roots" "$job/modules" "$job/targets" >"$job/audit"
cd "$tree"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
compile() {
    file=$(printf %s "$1" | tr . /)
    if [ "$1" != MakotoPkg.Defs ]; then echo "Checking $1"; fi
    module=$1
    shift
    if ! lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" -o "$file.olean" "$file.lean" >"$job/log" 2>&1 ||
       ! leanchecker "$module" >>"$job/log" 2>&1; then
        tail -c 3500 "$job/log" >&2
        exit 1
    fi
}
compile MakotoPkg.Defs -Dlinter.unusedVariables=false
# Each plan lists its support modules before generated users.
for name in $modules; do
    compile "$name"
    cmp "$job/$name.lean" "$name.lean"
done
lean -j1 -s131072 -M6800 -DwarningAsError=true --stdin <"$job/audit"
cmp "$job/Defs.lean" MakotoPkg/Defs.lean
for name in $support; do cmp "$s1/$name.lean" "$name.lean"; done
while IFS= read -r name; do
    rel=$(printf %s "$name" | tr . /)
    cmp "$(source_path "$name")" "$rel.lean"
    cmp "$checked/$rel.lean" "$rel.lean"
done <"$job/reuse"
