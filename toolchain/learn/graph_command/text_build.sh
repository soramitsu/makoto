#!/bin/sh
# Build the program that draws the body of one fitted network, and the tests
# of the modules here.
#   text_build.sh COMPILER NEW_PROGRAM NEW_TESTS
set -eu
if [ "$#" != 3 ]; then echo "usage: text_build.sh COMPILER NEW_PROGRAM NEW_TESTS" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=$3
set --
for name in base/diag syntax/syn_ast syntax/syn_check syntax/syn_codes syntax/syn_format syntax/syn_lex syntax/syn_parse syntax/syn_unicode \
    certify/cert_text certify/cert_value core/wire core/declarations core/execution core/specs image/image image/core_ids image/core_types \
    learn/sequence/decoder learn/sequence/handoff learn/stream/rows learn/stream/count learn/stop/guard learn/predicate/decision \
    learn/function/ordering learn/function/program learn/general/model learn/hidden_graph/data learn/hidden_graph/network learn/real learn/structured/affine \
    learn/general/ordered learn/dynamic/element learn/dynamic/layout learn/records/branches src/tokens src/lex \
    learn/structured_command/lstr_rows learn/structured_command/lstr_model learn/structured_command/lstr_body; do
    set -- "$@" "$root/toolchain/$name"
done
for name in text clip decision program handoff stream loop stop sequence edges columns hidden outputs feature graph dynamic; do
    set -- "$@" "$root/toolchain/learn/graph_command/lgra_$name"
done
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/graph_command/text_main.mkt" "$program" --host --tests "$tests" \
    --std "binary64 byte_index byte_writer bytes decimal directory fs hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8" -- "$@"
