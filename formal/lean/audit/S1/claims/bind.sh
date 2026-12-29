#!/bin/sh
# Bind all observer statements and check their original receipt bytes.
set -eu
name=$1 input=$2 archive=$3 packet=$4
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
prelude=$here/../../../Makoto/Prelude.lean
mkdir "$packet/evidence"
cp "$archive" "$packet/archive"
"$S1_CONTRACTS" unpack "$name" "$packet/archive" "$packet/evidence" >"$packet/ofuda"
"$S1_GOALS" --release "$name" "$input/$name.ukehi" "$packet/ofuda" >/dev/null
"$S1_GOALS" --statement-inventory "$input/$name.ukehi" "$input/$name.statements" >"$packet/inventory"
"$RECEIPT_IDENTITY" receipt "$packet/ofuda" "$packet/inventory" "$prelude" "$packet/evidence" >/dev/null
"$S1_GOALS" --statements "$name" "$input/$name.json" "$input/$name.ukehi" \
    "$input/$name.statements" "$packet/ofuda" "$prelude" >"$packet/rows"
cmp "$archive" "$packet/archive"
