#!/bin/sh
# Build learn-fit, the test program of the modules here.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
# NEW_TESTS runs the #[test] functions of all modules. OPTIMIZE=-O1 builds
# faster.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=${3:-}
cd "$root"
modules=
add() { # DIRECTORY PREFIX NAME ...
    directory=toolchain/$1
    prefix=$2
    shift 2
    for name in "$@"; do modules="$modules $directory/$prefix$name"; done
}
add base '' diag
add syntax syn_ ast check codes lex parse unicode format
add certify cert_ text number value json digest
add core '' wire declarations execution specs
add image '' image core_ids core_types
add validate val_ print diag types spec flow profile body records graph items
add interp int_ big heap types code eval sched body world state builtin exec run report show admit
add prove '' pv_pretty
add learn '' real
add learn/big '' domain
add learn/extrema '' heap
add learn/plane '' report
add learn/geometry '' forms views
add learn/general '' model fit network tree bounded boosted ordered write distinct general_pool parameters general_search
add learn/dynamic '' element layout inputs columns
add src '' tokens lex
add learn/writers '' labels row_layout observe tree_input
add learn/records '' branches panel record_core emit
add learn/package lpkg_ options body
add learn/evaluate_command leval_ types json
add learn/minimize_command lmin_ json wide shape
add learn/benchmark_command lbench_ json
add learn/lookup_command llook_ signature
add learn/structured_command lstr_ body model
add learn/graph_command lgra_ text dynamic records
# In the order of their dependencies. The command lists them after these.
add learn/numeric_command lnum_ read rows shape dynamic measure heads text exact report fit
standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_filter
    json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8"
if [ -n "$tests" ]; then add learn/numeric_command lnum_ tests; fi
# The module paths have no blanks.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/learn/numeric_command/lnum_main.mkt "$program" ${tests:+--tests "$tests"} --host --std "$standard" -- $modules
