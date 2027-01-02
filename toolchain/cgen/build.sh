#!/bin/sh
# Build core-emit-c, which writes C for a program in Core JSON, or
# core-emit-metal, which writes one of its functions for Metal and is the
# last stage of `makotoc emit-metal`.
# usage: build.sh COMPILER NEW_PROGRAM [metal]
set -eu
usage() { echo "usage: build.sh COMPILER NEW_PROGRAM [metal]" >&2; exit 2; }
[ "$#" = 2 ] || { [ "$#" = 3 ] && [ "$3" = metal ]; } || usage
main=toolchain/cgen/${3:-main}.mkt
parts="core files text types memo unit layout own abi int walk big expr identity sha known fold profile crc
    range plan route suite call const sym cursor group mask skip emit exact hints reuse program"
if [ "$#" = 3 ]; then parts="core text types memo unit int range metal records launch feedback"; fi
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$root"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types
    toolchain/validate/val_print toolchain/validate/val_diag toolchain/validate/val_types toolchain/validate/val_spec
    toolchain/validate/val_flow toolchain/validate/val_profile toolchain/validate/val_body toolchain/validate/val_records
    toolchain/validate/val_graph toolchain/validate/val_items"
if [ "$#" = 2 ]; then
    modules="$modules toolchain/interp/int_big toolchain/interp/int_heap toolchain/interp/int_world"
fi
std="bytes decimal json sha256 byte_writer
    little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer
    file_snapshot path fs"
if [ "$#" = 2 ]; then host=; else
    host=--host
    std="$std binary64 directory float_shortest unicode"
    modules="$modules toolchain/base/diag"
    for name in number json text names value digest codes report files; do modules="$modules toolchain/certify/cert_$name"; done
    modules="$modules toolchain/commands/cmd_lessons toolchain/commands/cmd_report"
fi
for name in $parts; do modules="$modules toolchain/cgen/cg_$name"; done
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" $main "$out" $host --std "$std" -- $modules
