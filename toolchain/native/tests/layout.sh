#!/bin/sh
# Check that extent.mkt and the C compiler give the types of programs the
# same size, alignment and offsets.
#   sh layout.sh SEED TOOL FILE...
# TOOL is tests/layout.mkt, built. Programs that the seed refuses are left
# out.
set -eu
seed=$1 tool=$2
shift 2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-layout.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
count=0 total=0
for file do
    "$seed" < "$file" > "$work/program.c" 2> /dev/null || continue
    "$tool" < "$file" > "$work/checks" || { echo "$(basename "$file"): no layout"; exit 1; }
    cat "$work/checks" >> "$work/program.c"
    cc -std=c11 -w -fsyntax-only "$work/program.c" 2> "$work/error" || { echo "$(basename "$file"): $(grep -m 3 'error:' "$work/error")"; exit 1; }
    count=$((count + 1)) total=$((total + $(wc -l < "$work/checks")))
done
[ "$total" -gt 0 ] || { echo 'no type was checked'; exit 1; }
echo "$total sizes, alignments and offsets agree with the C compiler in $count programs"
