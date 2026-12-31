#!/bin/sh
# Require both emitters to agree with the independent package reader
# and compiler on every source format. Run each emitted test harness.
set -eu
derive=$1
driver=$2
seed=$3
checked=$4
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pinned=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

execute() {
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/verified.c" -o "$tmp/test"
    "$tmp/test"
}

build_library() {
    "$driver" source "$2" >"$tmp/input"
    for action in --build --build-checked; do
        translator=$seed
        if [ "$action" = --build-checked ]; then translator=$checked; fi
        "$translator" <"$tmp/input" >"$tmp/direct.c"
        "$derive" "$1" "$2" "$3" "$action" >"$tmp/verified.c"
        cmp "$tmp/direct.c" "$tmp/verified.c"
        execute
    done
    echo "Verified both builds of ${2##*/} under $1."
}

build_library source-archive-v1 "$pinned/aead" "$pinned/aead.pin"
build_library source-archive-v2 "$pinned/adler2" "$pinned/adler2.pin"
build_library source-archive-v2 "$pinned/ctr-current" "$pinned/ctr-current.pin"
build_library source-archive-v3 "$pinned/sha2-current" "$pinned/sha2-current.pin"
build_library source-archive-v4 "$pinned/ed25519" "$pinned/ed25519-current.pin"
build_library source-archive-v5 "$pinned/subtle" "$pinned/subtle.pin"
build_library source-archive-v6 "$pinned/hmac-closure/hmac" "$pinned/hmac.pin"
build_library source-archive-v7 "$pinned/base64" "$pinned/base64.pin"
build_library source-archive-v8 "$pinned/byteorder" "$pinned/byteorder.pin"
build_library source-archive-v9 "$pinned/keccak" "$pinned/keccak.pin"
build_library source-archive-v10 "$pinned/sha3" "$pinned/sha3.pin"
build_library source-archive-v11 "$pinned/arrayvec" "$pinned/arrayvec.pin"
build_library source-archive-v11 "$pinned/adler2" "$pinned/adler2-v11.pin"
build_library source-archive-v12 "$pinned/bytes" "$pinned/bytes.pin"
build_library source-model-v1 "$pinned/model_sample" "$pinned/model_sample.pin"
build_library source-model-v1 "$pinned/model_branches" "$pinned/model_branches.pin"
build_library source-model-v2 "$pinned/zeroize" "$pinned/zeroize.pin"
if [ "$#" = 5 ] && [ "$5" = full ]; then
    build_library source-archive-v1 "$here/norito-pinned/norito" "$here/norito-pinned/source.archive"
    build_library source-model-v1 "$pinned/model-closure/norito" "$pinned/norito-modern.pin"
elif [ "$#" != 4 ]; then
    exit 2
fi
