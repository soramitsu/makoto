#!/bin/sh
# Build the tools that check.sh uses, and the tests of the modules here.
#   build.sh COMPILER NEW_DIRECTORY
# The directory gets `main`, `cases` and `tests`.
set -eu
if [ "$#" != 2 ]; then echo "usage: build.sh COMPILER NEW_DIRECTORY" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
out=$2
mkdir "$out"
here=$root/toolchain/learn/benchmark_command
standard="binary64 byte_index byte_writer bytes decimal directory file_args file_buffer float_shortest fs hex json json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8"
set --
add() { # DIRECTORY PREFIX NAME ...
    directory=$1
    prefix=$2
    shift 2
    for name in "$@"; do modules="$modules $directory/$prefix$name"; done
}
modules=
add toolchain/base '' diag
add toolchain/certify cert_ text number value json digest
add toolchain/learn/minimize_command '' lmin_json
add toolchain/prove '' pv_pretty
add toolchain/learn '' real point history pool
add toolchain/core '' wire declarations execution specs
add toolchain/image '' image core_ids core_types
add toolchain/validate val_ print diag types spec flow profile body records graph items
add toolchain/interp int_ big heap types code eval sched body world state builtin exec run report show admit
add toolchain/cgen cg_ core files text types memo unit layout own abi int walk big expr identity sha known fold profile crc range plan route suite \
    call const sym cursor group mask skip emit exact hints reuse program
add toolchain/recipe '' rc_target
add toolchain/learn/evaluate_command leval_ json pure
# In the order of their dependencies. A program that includes the benchmark
# lists them after the modules above.
add toolchain/learn/benchmark_command lbench_ json times bands typed types symbols cases values fixture runner native report library state measure abi paired tune
build() { # MAIN NEW_PROGRAM [MODULE ...]
    main=$1
    program=$2
    shift 2
    cd "$root"
    # The names have no spaces.
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$main" "$program" ${tests:+--tests "$tests"} --host --std "$standard" -- $modules "$@"
}
tests=$out/tests
build "$here/main.mkt" "$out/main" toolchain/learn/benchmark_command/lbench_times_tests
tests=
build "$here/tests/cases_main.mkt" "$out/cases"
