#!/bin/sh
# Compare a selected source revision with the reviewed S1 model.
set -eu
dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
driver=$1
root=$2
shift 2
total=0
for file in exec ty spec host intrinsics contracts Instructions Control Values Words Heap Tasks Switch Effects Host Sync Environment SchemaSyntax; do
    rule=$file
    case "$file" in
        exec|ty|spec|host|intrinsics)
            source="$root/crates/makoto-core/src/$file.rs"
            mode=rust
            if [ "$file" = host ]; then rule=RustHost; fi ;;
        contracts) source="$root/std/intrinsics.spec.mkt"; mode=rust ;;
        *) source="$dir/../$file.lean"; mode=lean ;;
    esac
    tests=$("$driver" "$dir/rules/$rule.json" "$source" "$mode" "$@")
    total=$((total+tests))
done
suffix=
if [ "$#" -gt 0 ]; then
    test "$total" = 24
    suffix=", rejected $total changes"
fi
echo "S1 inventory checked 22 Core enums, HostOp, HeapOp and SyncOp, 11/17 modeled heap contracts, 6 arbitrary-precision constructors outside the model$suffix"
