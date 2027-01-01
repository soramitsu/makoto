#!/bin/sh
# Build the test program of the package functions of `kamotsu learn`.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
# NEW_TESTS runs the #[test] functions of all modules.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=${3:-}
cd "$root"
modules="toolchain/base/diag"
for name in codes digest files manifest names policy report schema semver sources text toml value; do modules="$modules toolchain/certify/cert_$name"; done
for name in git graph lock object strict toml control; do modules="$modules toolchain/sources/src_$name"; done
for name in number json; do modules="$modules toolchain/certify/cert_$name"; done
for name in lessons report record replace graph; do modules="$modules toolchain/commands/cmd_$name"; done
for name in ast check codes lex parse unicode; do modules="$modules toolchain/syntax/syn_$name"; done
for name in snapshot publish body scratch options options_tests; do modules="$modules toolchain/learn/package/lpkg_$name"; done
# The module paths have no blanks.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/learn/package/lpkg_test.mkt "$program" ${tests:+--tests "$tests"} --host \
    --std "binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json little_endian path sha256 unicode utf8" -- $modules
