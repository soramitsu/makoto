#!/bin/sh
# Build the tests of the modules here that write source text.
#   text_build.sh COMPILER NEW_PROGRAM NEW_TESTS
set -eu
if [ "$#" != 3 ]; then echo "usage: text_build.sh COMPILER NEW_PROGRAM NEW_TESTS" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=$3
set --
for name in base/diag syntax/syn_ast syntax/syn_check syntax/syn_codes syntax/syn_format syntax/syn_lex syntax/syn_parse syntax/syn_unicode \
    certify/cert_text core/wire core/declarations core/execution core/specs image/image image/core_ids image/core_types learn/general/model learn/big/domain \
    learn/evaluate_command/leval_types learn/structured_command/lstr_text learn/structured_command/lstr_rows learn/structured_command/lstr_model \
    learn/structured_command/lstr_body learn/structured_command/lstr_tree learn/structured_command/lstr_scalar learn/structured_command/lstr_vector; do
    set -- "$@" "$root/toolchain/$name"
done
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/structured_command/text_main.mkt" "$program" --tests "$tests" \
    --std "byte_index byte_writer bytes decimal hex json json_object json_string json_text json_value little_endian sha256 unicode utf8" -- "$@"
