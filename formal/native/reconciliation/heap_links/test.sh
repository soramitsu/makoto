#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/${here##*/}
else
    bin=$1
fi
reject() {
    rc=0
    "$bin" "$@" >"$dir/got" 2>"$dir/err" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/got"
}

printf 'changed' >"$dir/source"
reject "$dir/source" "$dir/source" "$dir/source" "$dir/ranges" "$dir/info"
grep -qx 'different register declarations' "$dir/err"
test ! -e "$dir/info"
test ! -e "$dir/ranges"
if [ -n "${MAKOTO_HEAP_BUILD:-}" ]; then
    b=$MAKOTO_HEAP_BUILD
    run_links() {
        "$bin" "$b/sail_heap_data.h" "$b/heap_model.o" "$b/sail-steps" \
            "$dir/ranges" "$dir/info" >"$dir/addresses"
    }
    reject "$b/sail_heap_data.h" "$dir/source" "$b/sail-steps" "$dir/ranges" "$dir/info"
    grep -qx 'wrong Mach-O header' "$dir/err"
    reject "$b/sail_heap_data.h" "$b/heap_model.o" "$b/heap_model.o" "$dir/ranges" "$dir/info"
    grep -qx 'wrong Mach-O header' "$dir/err"
    run_links
    test "$(wc -c <"$dir/info")" -eq 112
    test "$(wc -c <"$dir/addresses")" -eq 11128
    if [ -n "${MODEL_STORAGE:-}" ]; then
        test "$("$MODEL_STORAGE" ranges "$dir/ranges")" = 265916
    fi
    if run_links 2>/dev/null; then exit 1; fi
    echo 'Checked model object and linked addresses for 1,391 register roots.'
fi
