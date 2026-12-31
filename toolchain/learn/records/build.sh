#!/bin/sh
# build.sh SEED NEW_STUDY NEW_TESTS
set -eu
[ "$#" -eq 3 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tool=$(CDPATH='' cd "$here/../.." && pwd -P)
dynamic=$here/../dynamic
exec sh "$tool/build-tool.sh" "$1" "$here/study.mkt" "$2" --tests "$3" \
    --std 'bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text json_order byte_index makoto_digest path fs file_buffer file_snapshot' \
    -- "$here/branches" "$here/panel" "$here/panel_tests" "$here/emit" "$here/emit_tests" \
    "$dynamic/element" "$dynamic/columns" "$here/../general/ordered" "$tool/src/lex" "$tool/src/tokens"
