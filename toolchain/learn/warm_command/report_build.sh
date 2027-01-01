#!/bin/sh
# A reader for the command checks, independent of fitting and publication.
#   report_build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo 'usage: report_build.sh COMPILER NEW_PROGRAM' >&2; exit 2; }
tools=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
sh "$tools/build-tool.sh" "$1" "$tools/learn/warm_command/report_main.mkt" "$2" \
    --std 'binary64 byte_index byte_writer bytes decimal file_args file_buffer file_snapshot float_parse float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    "$tools/base/diag" "$tools/certify/cert_text" "$tools/certify/cert_value" "$tools/certify/cert_number" "$tools/certify/cert_json" \
    "$tools/learn/training/ltrain_messages" "$tools/learn/training/ltrain_timings"
