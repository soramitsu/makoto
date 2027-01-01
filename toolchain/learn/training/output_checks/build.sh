#!/bin/sh
set -eu
[ "$#" = 3 ] || { echo 'usage: build.sh SEED NEW_REPORT_CHECK NEW_CORE_CHECK' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
report=$(absolute "$2")
core=$(absolute "$3")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cd "$here/../../../.."
export OPTIMIZE=${OPTIMIZE:--O0}
sh toolchain/build-tool.sh "$seed" "$here/report_test.mkt" "$report" \
    --std 'binary64 byte_index byte_writer bytes decimal file_args file_buffer file_snapshot float_parse float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/../ltrain_messages" "$here/../ltrain_timings"
sh "$here/../../proof_command/core-build.sh" "$seed" "$here/core_test.mkt" "$core"
