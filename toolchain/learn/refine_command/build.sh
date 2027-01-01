#!/bin/sh
# Build the tools that check.sh uses.
#   build.sh COMPILER NEW_DIRECTORY
# The directory gets `cases`, `tests` with the tests of the modules here, and
# `judge` for the group `verdicts`.
set -eu
if [ "$#" != 2 ]; then echo "usage: build.sh COMPILER NEW_DIRECTORY" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
mkdir "$out"
cd "$root"
standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules=
add() { # DIRECTORY PREFIX NAME ...
    directory=toolchain/$1
    prefix=$2
    shift 2
    for name in "$@"; do modules="$modules $directory/$prefix$name"; done
}
add base '' diag
add certify cert_ text number value json digest
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn '' real point history pool bit_tree/forest
add core '' wire declarations execution specs
add image '' image core_ids core_types
add validate val_ print diag types spec flow profile body records graph items
add interp int_ big heap types code eval sched body world state builtin exec run report show admit
add cgen cg_ core files text types memo unit layout own abi int walk big expr identity sha known fold profile crc range plan route suite \
    call const sym cursor group mask skip emit exact hints reuse program
add recipe rc_ target
add learn/evaluate_command leval_ json pure
add learn/benchmark_command lbench_ json times bands typed types symbols cases values fixture runner native report library state measure
add syntax syn_ ast codes unicode lex check parse format
# In the order of their dependencies. The command also needs trial, native,
# output, refine and command, which use the package driver and have no tests of
# their own.
add learn/refine_command lref_ text rules payload plain paths pairs shared slots guards schedules neighbors search repairs harness measure fit
# The names have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/learn/refine_command/lref_cases.mkt "$out/cases" --tests "$out/tests" --host --std "$standard" -- $modules
# The comparison of piece compare_command, for the verdicts.
modules=
add core '' wire declarations specs execution
add image '' image core_ids core_types
add base '' diag
add certify cert_ text value number json
add learn/evaluate_command leval_ pure
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn/benchmark_command lbench_ json
add learn/equivalence '' bdd word
add learn/compare_command lcmp_ model code control loops reserve fusion words align sym order contract path induct predicate witness symbolic prove
# shellcheck disable=SC2086
exec sh toolchain/build-tool.sh "$compiler" toolchain/learn/refine_command/lref_judge.mkt "$out/judge" --host --std "$standard" -- $modules
