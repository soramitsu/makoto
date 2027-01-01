#!/bin/sh
# Build the recording reader with the same proof functions as kamotsu learn.
set -eu
[ "$#" = 2 ] || { echo 'usage: build.sh COMPILER NEW_PROGRAM' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
out=$(absolute "$2")
cd "$(dirname "$0")/../../../.."
std="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs
     hex json json_filter json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules=
add() {
    directory=toolchain/$1 prefix=$2
    shift 2
    for name do modules="$modules $directory/$prefix$name"; done
}
add core '' wire declarations specs execution
add image '' image core_ids core_types
add base '' diag
add certify cert_ text value number json digest
add learn/evaluate_command leval_ types options json pure
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn/benchmark_command lbench_ json
add learn/equivalence '' bdd word contract_id core_integer
add learn/compare_command lcmp_ model code control loops reserve fusion words align sym order contract path induct \
    predicate witness symbolic prove rows digest laws refine typed prices request
# Module names have no spaces.
# shellcheck disable=SC2086
exec sh toolchain/build-tool.sh "$seed" toolchain/learn/equivalence/recordings/main.mkt "$out" \
    --host --std "$std" -- $modules
