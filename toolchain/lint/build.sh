#!/bin/sh
# Build makoto-lint, the linter for the sources of a checked program.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$root"
sh toolchain/build-tool.sh "$compiler" toolchain/lint/main.mkt "$out" --std "bytes decimal json sha256
    byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args
    file_buffer file_snapshot path fs" -- toolchain/core/wire toolchain/core/declarations \
    toolchain/core/execution toolchain/core/specs toolchain/image/image toolchain/image/core_ids \
    toolchain/image/core_types toolchain/base/diag toolchain/syntax/syn_unicode toolchain/syntax/syn_codes \
    toolchain/syntax/syn_ast toolchain/syntax/syn_lex toolchain/lint/lint
