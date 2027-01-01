#!/bin/sh
# Read the timing reports without importing the native measurement code.
set -eu
[ "$#" = 2 ] || { echo 'usage: build.sh SEED OUTPUT' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case "$1" in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
case "$2" in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$here/../../../.."
sh toolchain/build-tool.sh "$seed" "$here/main.mkt" "$out" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_parse float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/../ltrain_messages" "$here/../ltrain_timings" \
    "$here/state_panels" "$here/state_refine" "$here/../../refine_command/lref_admission" "$here/state_admission"
