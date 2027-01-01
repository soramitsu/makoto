#!/bin/sh
# Build a Learn proof fixture runner with the checked Core interpreter.
set -eu
[ "$#" -eq 3 ] || { echo 'usage: core-build.sh SEED MAIN OUT' >&2; exit 2; }
absolute() { case $1 in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
main=$(absolute "$2")
out=$(absolute "$3")
cd "$(dirname "$0")/../../.."
modules='toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types'
for name in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$name"; done
for name in big heap types code eval sched body world state builtin exec run admit; do modules="$modules toolchain/interp/int_$name"; done
modules="$modules toolchain/certify/cert_text toolchain/learn/evaluate_command/leval_pure toolchain/learn/proof_command/lproof_core"
standard='bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object
    json_text byte_index file_args file_buffer file_snapshot path fs unicode'
export OPTIMIZE=${OPTIMIZE:--O0}
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" "$main" "$out" --std "$standard" -- $modules
