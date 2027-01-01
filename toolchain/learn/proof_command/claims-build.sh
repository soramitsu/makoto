#!/bin/sh
# Build the command-level proof checks, including the theorem output parser.
set -eu
[ "$#" = 3 ] || { echo "usage: claims-build.sh SEED PROGRAM TESTS" >&2; exit 2; }
absolute() { case $1 in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
out=$(absolute "$2")
tests=$(absolute "$3")
cd "$(dirname "$0")/../../.."
modules=toolchain/base/diag
add() {
    prefix=toolchain/$1
    shift
    for name do modules="$modules $prefix$name"; done
}
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items
add interp/int_ big heap types code eval sched body world state builtin exec run admit
add certify/cert_ codes digest files manifest names policy report schema semver sources text toml value number json
add sources/src_ toml object
add recipe/rc_ base archive
add lean/ln_ process measure toolchain
add prove/ pv_pretty
add learn/minimize_command/lmin_ json wide shape
add learn/evaluate_command/leval_ types json pure
add learn/benchmark_command/lbench_ json
add learn/general/ model write
add learn/numeric_command/ lnum_shape
add learn/identity/src/ ids layout literals values blocks graph
add learn/equivalence/ bdd word core_integer contract_id lean_terms lean_layout lean_places lean_expr lean_rank
add learn/compare_command/lcmp_ model align code contract control rows digest finite cases domain fusion \
    induct laws loops order path predicate prices prove refine reserve sym symbolic typed witness words \
    lean_text lean_body lean_hint lean_module lean claim
add learn/proof_command/ lproof_core
standard='binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest
    fs git_tree hex json json_filter json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8'
export OPTIMIZE=${OPTIMIZE:--O0}
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" toolchain/learn/proof_command/lproof_claims.mkt "$out" --tests "$tests" --host --std "$standard" -- $modules
