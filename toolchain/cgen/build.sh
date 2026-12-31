#!/bin/sh
# Build core-emit-c, which writes C for a program in Core JSON.
# usage: build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$root"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types
    toolchain/validate/val_print toolchain/validate/val_diag toolchain/validate/val_types toolchain/validate/val_spec
    toolchain/validate/val_flow toolchain/validate/val_profile toolchain/validate/val_body toolchain/validate/val_records
    toolchain/validate/val_graph toolchain/validate/val_items toolchain/interp/int_world"
for name in core files text types memo unit layout own abi int walk big expr identity sha known fold profile crc \
    range plan route suite call const sym cursor group mask skip emit exact hints reuse program; do
    modules="$modules toolchain/cgen/cg_$name"
done
sh toolchain/build-tool.sh "$compiler" toolchain/cgen/main.mkt "$out" --std "bytes decimal json sha256 byte_writer
    little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer
    file_snapshot path fs" -- $modules
