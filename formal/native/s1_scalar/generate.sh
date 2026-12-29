#!/bin/sh
# The caller supplies a fresh working directory and the checked executables.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
templates=$here/templates
bundle=$1 table=$2 through=$3 job=$4
case "$table" in minimum|distance|loop|rec) ;; *) exit 2;; esac
case "$through" in verified|automatic|published|identity) ;; *) exit 2;; esac
b=$bundle/s1/$table
config=$templates/$table.json
mkdir "$job" "$job/evidence"
prelude=$here/../../lean/Makoto/Prelude.lean
"$S1_SCALAR" stage "$templates" "$config" "$b" "$job" >"$job/tasks"
"$RECEIPT_IDENTITY" receipt "$job/manifest" "$job/statements" "$prelude" "$job/evidence"
: >"$job/empty"
while read -r kind num; do
    case "$kind" in
        source)
            "$SCALAR_SOURCES" --mixed "$job/$num.source" >"$job/$num.terms"
            "$S1_RENDER_DRIVER" --direct "$job/$num.request" "$job/empty" >"$job/$num.limits";;
        matrix) "$KERNEL_CASES" matrix "$job/$num.matrix" >"$job/$num.call";;
        *) exit 1;;
    esac
done <"$job/tasks"
# Always compare the independent calls before emitting further proofs.
"$S1_SCALAR" verified "$templates" "$config" "$job" >"$job/verified.lean"
if [ "$through" = verified ]; then exit 0; fi
"$S1_SCALAR" automatic "$templates" "$config" "$job" >"$job/automatic.lean"
if [ "$through" = automatic ]; then exit 0; fi
folder=$b/locked/target/release/arith.evidence
for file in "$folder"/* "$folder"/.[!.]* "$folder"/..?*; do
    if [ ! -e "$file" ] && [ ! -L "$file" ]; then continue; fi
    [ -f "$file" ] && [ ! -L "$file" ] || exit 1
    printf '%s\000' "${file##*/}"
done >"$job/names"
"$S1_SCALAR" published "$templates" "$job/manifest" "$config" "$job/names" >"$job/published.lean"
if [ "$through" = published ]; then exit 0; fi
"$S1_SCALAR" identity "$templates" "$job/manifest" "$job/inventory" "$prelude" "$config" >"$job/identity.lean"
