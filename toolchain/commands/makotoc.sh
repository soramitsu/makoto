#!/bin/sh
# Build makotoc, the compiler driver as a program. It starts the kamotsu
# beside it.
# usage: makotoc.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: makotoc.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
cd "$(dirname "$0")/../.."
sh toolchain/build-tool.sh "$compiler" toolchain/commands/makotoc.mkt "$out" \
    --std "bytes little_endian path fs directory file_args decimal" --host
