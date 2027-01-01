#!/bin/sh
# Replay the closure and model recordings from revision 776a4a1c0 through
# the modules used by kamotsu learn. Only the fixtures come from the other port.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
here=toolchain/learn/equivalence/model_recordings
cases=toolchain/contract_model/cases
standard="binary64 byte_index byte_writer bytes decimal file_args file_buffer file_snapshot float_shortest fs
    hex json json_filter json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/specs toolchain/core/execution
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/base/diag
    toolchain/certify/cert_text toolchain/certify/cert_value toolchain/certify/cert_number
    toolchain/certify/cert_json toolchain/certify/cert_digest toolchain/learn/evaluate_command/leval_pure
    toolchain/learn/equivalence/bdd toolchain/learn/equivalence/word toolchain/learn/equivalence/contract_id"
for name in model code control loops reserve fusion words align sym order contract path induct predicate witness symbolic prove rows digest; do
    modules="$modules toolchain/learn/compare_command/lcmp_$name"
done
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$tmp/replay" --std "$standard" -- $modules "$here/model_answers"
"$tmp/replay" "$cases/core.json" "$cases/digests.txt" "$cases/models.txt"
