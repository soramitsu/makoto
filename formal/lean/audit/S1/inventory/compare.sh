#!/bin/sh
# Compare a selected source revision with the reviewed S1 model.
set -eu
dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
driver=$1
root=$2
shift 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-lists.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# The schema of the Core wire, the ordinals generated from it and the table of
# the names of the intrinsic procedures.
cat "$root/toolchain/core/declarations.mkt" "$root/toolchain/core/specs.mkt" "$root/toolchain/core/execution.mkt" \
    "$root/toolchain/image/core_ids.mkt" "$root/toolchain/image/core_types.mkt" >"$tmp/core"
total=0
for file in exec ty spec CoreHost intrinsics contracts Instructions Control Values Words Heap Tasks Switch Effects Host Sync Environment SchemaSyntax; do
    mode=makoto
    case "$file" in
        exec|ty|spec|CoreHost|intrinsics) source=$tmp/core ;;
        contracts) source=$root/std/intrinsics.spec.mkt ;;
        *) source=$dir/../$file.lean; mode=lean ;;
    esac
    tests=$("$driver" "$dir/rules/$file.json" "$source" "$mode" "$@")
    total=$((total+tests))
done
suffix=
if [ "$#" -gt 0 ]; then
    test "$total" = 24
    suffix=", rejected $total changes"
fi
echo "S1 inventory checked 21 Core choices, 8 host parameter kinds, HostOp, HeapOp and SyncOp, 11/17 modeled heap contracts, 6 arbitrary-precision constructors outside the model$suffix"
