#!/bin/sh
# Build the observer of the generated obligations from a copy of the
# production modules, which stays next to it for a later comparison.
#   goals.sh ROOT NEW_COPY NEW_PROGRAM
# Prints a JSON object with the SHA-256 of each source file of the program.
set -eu
[ "$#" = 3 ] || { echo "usage: goals.sh ROOT NEW_COPY NEW_PROGRAM" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$1 copy=$2 out=$3
case $out in /*) ;; *) out=$PWD/$out ;; esac
compiler=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
case $compiler in /*) ;; *) compiler=$PWD/$compiler ;; esac
sh "$here/freeze.sh" copy "$root" "$copy" toolchain/core toolchain/image toolchain/validate \
    toolchain/interp toolchain/obligations toolchain/nativeproof
copy=$(CDPATH='' cd "$copy" && pwd -P)
build=$copy/formal/lean/audit/S1/observers/build.sh
MAKOTO_TOOL_SOURCES=$copy/sources sh "$build" "$compiler" "$out" goals >&2
sh "$build" "$compiler" "$out" goals >&2
cd "$copy"
sed "s|^$copy/||" sources | sort -u | while IFS= read -r file; do shasum -a 256 "$file"; done |
    awk 'BEGIN { printf "{" } { printf "%s\"%s\":\"%s\"", sep, $2, $1; sep = "," } END { print "}" }'
