#!/bin/sh
# Build a program from the comparison modules.
#   build.sh COMPILER MAIN.mkt NEW_PROGRAM [NEW_TESTS]
set -eu
case $# in 3 | 4) ;; *) echo "usage: build.sh COMPILER MAIN.mkt NEW_PROGRAM [NEW_TESTS]" >&2; exit 2 ;; esac
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) main=$2 ;; *) main=$PWD/$2 ;; esac
case $3 in /*) out=$3 ;; *) out=$PWD/$3 ;; esac
case ${4-} in '' | /*) tests=${4-} ;; *) tests=$PWD/$4 ;; esac
cd "$root"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in work walk model same blocks state scalar control loops reservations fusion; do
    modules="$modules toolchain/contract_model/cm_$m"; done
for m in eq_bdd eq_word eq_value eq_frame eq_predicate eq_closure eq_relation eq_contract eq_path eq_loops eq_semantic \
    eq_report eq_regions equivalence refinement; do modules="$modules toolchain/equivalence/$m"; done
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$main" "$out" ${tests:+--tests "$tests"} --std "bytes decimal json sha256
    byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args
    file_buffer file_snapshot path fs" -- $modules
