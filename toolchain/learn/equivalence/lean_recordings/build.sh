#!/bin/sh
# Build the Learn text generator without the package or the proof runner.
# Usage: sh build.sh SEED NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo 'usage: build.sh SEED NEW_PROGRAM' >&2; exit 2; }
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) program=$2 ;; *) program=$PWD/$2 ;; esac
cd "$(dirname "$0")/../../../.."
base=toolchain/learn/equivalence
compare=toolchain/learn/compare_command
exec sh toolchain/build-tool.sh "$compiler" "$base/lean_recordings/main.mkt" "$program" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_filter json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/learn/minimize_command/lmin_json \
    toolchain/prove/pv_pretty toolchain/learn/benchmark_command/lbench_json \
    "$base/core_integer" "$base/lean_terms" "$base/lean_layout" "$base/lean_places" "$base/lean_expr" "$base/lean_rank" \
    "$compare/lcmp_lean_hint" "$compare/lcmp_lean_body" "$compare/lcmp_lean_text" "$compare/lcmp_lean_module"
