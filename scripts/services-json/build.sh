#!/bin/sh
# Stage the client and oracle separately. Only the client sees serde_json.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../.." && pwd)
seed=${1:?expected Makoto seed}
work=${2:?expected an empty work directory}
mode=${3:-}
case "$mode" in
    generic) oracles=reference ;;
    typed) oracles=typed_reference ;;
    tests) oracles='reference typed_reference' ;;
    *) echo 'Expected generic, typed or tests' >&2; exit 2 ;;
esac

compile() {
    output=$work/$1
    "$seed" < "$output.mkt" > "$output.c"
    if [ "$mode" = tests ]; then
        set -- -O0 -DMAKOTO_TEST
    else
        set -- -O2
    fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 "$@" -Werror=return-type -Werror=incompatible-pointer-types \
        "$output.c" -o "$output"
}

if [ "$mode" != tests ]; then
    client=$work/client-src
    mkdir "$client"
    cat "$here/client.mkt" "$here/receipt.mkt" > "$client/main.mkt"
    cp "$root"/libraries/serde_json/src/*.mkt "$client/"
    sh "$root/toolchain/input.sh" "$client" json_scan json_read json_write json_float \
        json_serde json_canon json_message json_debug > "$work/client.mkt"
    compile client
fi

for oracle in $oracles
do
    sh "$root/toolchain/maintainer/reference-input.sh" "$here/$oracle.mkt" "$work/$oracle-src" \
        bytes utf8 json_string json_text json decimal json_value byte_index json_object \
        hex little_endian byte_writer json_order -- wire > "$work/reference.mkt"
    compile reference
    if [ "$mode" = tests ]; then
        "$work/reference"
    fi
done
