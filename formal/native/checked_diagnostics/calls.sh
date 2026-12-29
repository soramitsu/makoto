#!/bin/sh
# The caller supplies a reproduced library and the same immutable Core.
set -eu
[ "$#" = 5 ] || exit 2
checker=$1
image=$2
core=$3
diagnostics=$4
work=$5
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
mkdir "$work"
"$checker" calls "$core" "$diagnostics" "$work" > "$work/plan"
cc -std=c11 -Wall -Wextra -Werror "$here/call.c" -o "$work/call"
while read -r id fid width count size; do
    status=0
    "$work/call" "$image" "$fid" "$width" "$count" "$size" \
        > "$work/$id.out" 2> "$work/$id.err" || status=$?
    printf '%s' "$status" > "$work/$id.status"
done < "$work/plan"
"$checker" observed "$core" "$diagnostics" "$work"
