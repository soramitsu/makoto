#!/bin/sh
# Build the tools that check.sh uses.
#   build.sh COMPILER NEW_DIRECTORY
# The directory gets `engine`, the comparison of two functions of a Core
# program, and `tests` with the tests of the modules here. The command itself
# needs the package driver: see package_build.sh.
set -eu
if [ "$#" != 2 ]; then echo "usage: build.sh COMPILER NEW_DIRECTORY" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
mkdir "$out"
cd "$root"
standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_filter json_object json_order json_string json_text json_value little_endian path sha256 unicode utf8"
modules=
add() { # DIRECTORY PREFIX NAME ...
    directory=toolchain/$1
    prefix=$2
    shift 2
    for name in "$@"; do modules="$modules $directory/$prefix$name"; done
}
add core '' wire declarations specs execution
add image '' image core_ids core_types
add base '' diag
add certify cert_ text value number json digest names
add sources src_ toml object
add certify cert_ toml codes schema semver report manifest
add learn/evaluate_command leval_ types options json pure
add learn/minimize_command lmin_ json
add prove pv_ pretty
add learn/benchmark_command lbench_ json
add learn/equivalence '' bdd word contract_id core_integer lean_terms lean_layout lean_places lean_expr lean_rank
add recipe rc_ archive base
add lean ln_ process measure toolchain
add interp int_ big heap types code eval body sched world state builtin exec run
add validate val_ print diag types spec flow profile body records graph items
add interp int_ admit
# In the order of their dependencies. The command also needs options, load and
# command, which use the package driver and have no tests of their own.
add learn/compare_command lcmp_ model code control loops reserve fusion words align sym order contract path induct \
    predicate witness symbolic prove rows digest laws refine typed prices request finite cases domain lean_hint \
    lean_body lean_text lean_module lean
# Controls for the comparison engine only. The installed driver has its
# own module list.
add learn/compare_command lcmp_ frame_tests option_tests
# The names have no spaces.
# shellcheck disable=SC2086
exec sh toolchain/build-tool.sh "$compiler" toolchain/learn/compare_command/engine_main.mkt "$out/engine" --tests "$out/tests" --host --std "$standard" -- $modules
