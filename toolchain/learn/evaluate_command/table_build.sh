#!/bin/sh
# Build the reader of labeled tables, and the tests of the modules here that
# need no package.
#   table_build.sh COMPILER NEW_PROGRAM NEW_TESTS
set -eu
if [ "$#" != 3 ]; then echo "usage: table_build.sh COMPILER NEW_PROGRAM NEW_TESTS" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=$3
set --
for name in base/diag certify/cert_text certify/cert_value certify/cert_number certify/cert_json certify/cert_digest \
    learn/big/domain; do set -- "$@" "$root/toolchain/$name"; done
for name in types json cells file rows table options table_tests options_tests; do
    set -- "$@" "$root/toolchain/learn/evaluate_command/leval_$name"
done
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/evaluate_command/table_main.mkt" "$program" --tests "$tests" --host \
    --std "binary64 byte_index byte_writer bytes decimal directory float_shortest fs hex json little_endian path sha256 unicode utf8" -- "$@"
