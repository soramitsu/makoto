#!/bin/sh
# Build the test program of the warm starts of `kamotsu learn`.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
# NEW_TESTS runs the #[test] functions of all modules.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=${3:-}
cd "$root"
modules=toolchain/base/diag
add() {
    prefix=$1
    shift
    for name do modules="$modules toolchain/$prefix$name"; done
}
add core/ wire declarations specs execution
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items
add interp/int_ big heap types code eval sched body world state builtin exec run admit normal model
add certify/cert_ text digest number json value
add syntax/syn_ ast check codes lex parse unicode utf8 format
add src/ tokens lex
add prove/ pv_pretty
add learn/ real plane/report extrema/heap general/distinct big/domain big/quotient geometry/forms geometry/views records/branches
add learn/dynamic/ element layout inputs columns
add learn/writers/ labels row_layout observe tree_input
add learn/records/ panel record_core emit
add learn/general/ model fit network tree bounded boosted ordered write general_pool parameters general_search
add learn/evaluate_command/leval_ cells execute file json layout pure rows table types
add learn/exact/ basis compact cuts features fitting interval linear minimax models options planes planes_tree ratio sampler \
    segments lex_anchors lex_division lex_formula lex_oracle lex_render lex_result lex_signature
add learn/package/lpkg_ body options
add learn/minimize_command/lmin_ json wide shape
add learn/benchmark_command/lbench_ json cases
add learn/lookup_command/llook_ signature
add learn/structured_command/lstr_ body model
add learn/graph_command/lgra_ text dynamic records
add learn/numeric_command/lnum_ read rows shape dynamic measure heads text exact report fit
add learn/warm_command/lwarm_ domain loop loop_tests report rows split start wide small fit copy
add learn/exact/ search lex_heads lex_miss
add learn/warm_command/ lwarm_seeds
# The module paths have no blanks.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/learn/warm_command/lwarm_test.mkt "$program" ${tests:+--tests "$tests"} --host \
    --std "binary64 byte_index byte_pool byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json
    json_filter json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8" -- $modules
