#!/bin/sh
# Supply the independent term renderer with the original inventory and
# each raw row. Makoto selects the checked table or counterexample.
set -eu
[ "$#" = 3 ] || exit 2
name=$1 folder=$2 job=$3
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
"$S1_SCALAR" joined-terms "$folder" "$job" >"$job/terms"
while IFS= read -r term; do
    "$S1_RENDER_DRIVER" --terms "$job/$term.request" >"$job/$term.term"
done <"$job/terms"
"$S1_SCALAR" joined-packet "$here/templates" "$name" "$folder" "$job"
