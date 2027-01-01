#!/bin/sh
# Build core-run, the reference interpreter for Core.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
absolute() { case $1 in /*) echo "$1" ;; [A-Za-z]:[/\\]*) cygpath -u -- "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
cd "$root"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run record report cover options show cases candidate normal model contract admit; do
    modules="$modules toolchain/interp/int_$m"
done
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/interp/main.mkt "$out" --std "bytes decimal json sha256
    byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args
    file_buffer file_snapshot path fs" -- $modules
