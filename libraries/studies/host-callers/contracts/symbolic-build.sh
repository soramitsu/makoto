#!/bin/sh
# Build the program that writes the callers for symbolic.sh.
#   symbolic-build.sh NEW_PROGRAM
# BIN names the toolchain directory.
set -eu
[ "$#" = 1 ] || { echo "usage: symbolic-build.sh NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../../.." && pwd -P)
exec sh "$root/toolchain/build-tool.sh" "${BIN:-$root/target/toolchain}/makoto-seed" \
    "$root/libraries/studies/host-callers/contracts/symbolic.mkt" "$1" \
    --std "bytes byte_index byte_writer little_endian hex json utf8 file_args file_buffer file_snapshot fs sha256 \
makoto_digest directory path unicode decimal binary64 float_shortest" \
    -- "$root/toolchain/base/diag" "$root/toolchain/certify/cert_text" "$root/toolchain/certify/cert_number" \
    "$root/toolchain/certify/cert_json" "$root/toolchain/certify/cert_value" "$root/libraries/studies/proof_rows"
