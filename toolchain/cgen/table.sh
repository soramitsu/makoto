#!/bin/sh
# Compare cg_files.mkt with the C sources it copies, or write it again.
#   table.sh [COMPILER] [check|write]
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cgen.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
OPTIMIZE=${OPTIMIZE:--O1} sh "$root/toolchain/build-tool.sh" "$seed" "$root/toolchain/cgen/table.mkt" "$tmp/table" \
    --std "bytes sha256 little_endian file_buffer file_args file_snapshot path fs"
src=$root/crates/makoto-cgen/src
set -- "${2:-check}"
"$tmp/table" "$root/toolchain/cgen/fragments.c" "$src/utf8.c" "$src/crc64.c" "$src/copy_crc.c" "$src/crc16.c" \
    "$src/sha256.c" "$src/sha256/byte_pair.c" "$src/sha256/arm64.h" \
    "$src/sha256/rounds.metal" "$src/unroll.h" "$src/checked_product.h" \
    "$src/checked_sum.h" "$src/bigint.h" "$src/env_lookup.h" "$src/test_world.c" "$src/stream_prefix.h" \
    "$src/parallel.c" > "$tmp/cg_files.mkt"
case $1 in
    check) cmp "$tmp/cg_files.mkt" "$root/toolchain/cgen/cg_files.mkt" ;;
    write) cp "$tmp/cg_files.mkt" "$root/toolchain/cgen/cg_files.mkt" ;;
    *) echo "usage: table.sh [COMPILER] [check|write]" >&2; exit 2 ;;
esac
