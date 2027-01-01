#!/bin/sh
# Compare an RS16 package with pinned Rust vectors and an independent encoder.
#   sh compare.sh PACKAGE VECTORS
# PACKAGE holds src/rs16.mkt and its companion. VECTORS is the file
# conformance/rs16_vectors.txt of iroha_primitives. BIN names the toolchain
# directory. CHECKED=1 checks every contract while the comparison runs, which is
# slower. Otherwise the copy has no contracts (../plain.awk).
set -eu
[ "$#" = 2 ] || { echo "usage: compare.sh PACKAGE VECTORS" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
compiler=$bin/makoto-seed
[ "${CHECKED:-0}" != 1 ] || compiler=$bin/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-rs16.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1/src/rs16.spec.mkt" "$tmp/"
if [ "${CHECKED:-0}" = 1 ]; then cp "$1/src/rs16.mkt" "$tmp/"; else awk -f "$here/../plain.awk" "$1/src/rs16.mkt" > "$tmp/rs16.mkt"; fi
sh "$root/toolchain/build-tool.sh" "$compiler" "$here/compare.mkt" "$tmp/compare" \
    --std "bytes byte_index hex decimal fs file_args sha256" -- "$here/reference" "$tmp/rs16"
"$tmp/compare" "$2"
