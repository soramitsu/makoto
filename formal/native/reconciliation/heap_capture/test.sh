#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_capture
else
    bin=$1
fi
reject() {
    rc=0
    "$bin" "$@" >"$dir/out" 2>"$dir/error" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/out"
}
check() {
    input=$here/../$2
    "$bin" rewrite "$1" "$2" "$input" >"$dir/result"
    if command -v sha256sum >/dev/null; then
        hash=$(sha256sum <"$dir/result")
    else
        hash=$(shasum -a 256 <"$dir/result")
    fi
    test "${hash%% *}" = "$3"
    cat "$input" "$input" >"$dir/repeated"
    reject rewrite "$1" "$2" "$dir/repeated"
    reject rewrite "$1" "$2" "$dir/empty"
}
: >"$dir/empty"
check gmp sail_heap_epoch.c 6bd196444e59e5bd4895f1fb240952f84963c5a6316667f818046011a60e0b7f
check transient sail_heap.c 7bee8f500d4dcd7c07e728c4cd86499d7d1ee6fd680b8df1b7fae713405f2ee9
check transient sail_heap_epoch.c 13a6895361e532e57fa5c82ccb4cac79e54b37283b3faf1fc351fcd7e106af49
check prefix sail_heap.c d2ecdaf37b00a9518f98511b9dc469a9ead5532dcb2af8ceac7f4d2eb21f3ef2
check prefix sail_heap_transient.h 971e437387e2b6a3855f6a634e7fceb2fc117ecc5a44eff235c7b452f689b464
reject bank "$dir/empty"
reject stage epoch "$dir" "$here" "$dir" "$dir/empty"
test "$(cat "$dir/error")" = 'different first-step input'
ln -s empty "$dir/link"
reject stage bank "$dir" "$here" "$dir" "$dir/link"
test "$(cat "$dir/error")" = 'invalid entry input'
test ! -e "$dir/request"
echo "Checked five heap observer rewrites, repeated and missing anchors, and capture input refusals."
