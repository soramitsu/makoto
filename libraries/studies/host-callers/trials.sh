#!/bin/sh
# Build the program that report.sh, diagnostics/check.sh and
# diagnostics/remaining.sh run.
#   trials.sh NEW_PROGRAM
# BIN names the toolchain directory.
set -eu
[ "$#" = 1 ] || { echo "usage: trials.sh NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
certify=$root/toolchain/certify
here=$root/libraries/studies/host-callers
exec sh "$root/toolchain/build-tool.sh" "${BIN:-$root/target/toolchain}/makoto-seed" "$here/trials.mkt" "$1" \
    --std "bytes byte_index byte_writer little_endian hex json utf8 file_args file_buffer file_snapshot fs sha256 \
directory path unicode decimal binary64 float_shortest" \
    -- "$root/toolchain/base/diag" "$certify/cert_text" "$certify/cert_number" "$certify/cert_json" \
    "$certify/cert_toml" "$certify/cert_value" "$certify/cert_codes" "$certify/cert_names" "$certify/cert_digest" \
    "$certify/cert_files" "$certify/cert_report" "$certify/cert_sources" "$certify/cert_inventory" \
    "$root/libraries/studies/proof_rows" "$root/libraries/studies/proof_lock" "$here/trial_export" \
    "$here/trial_report" "$here/trial_check" "$here/trial_remaining"
