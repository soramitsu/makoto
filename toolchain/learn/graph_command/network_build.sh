#!/bin/sh
# Build the program that writes the test networks of the graph emitters.
#   network_build.sh COMPILER NEW_PROGRAM
set -eu
if [ "$#" != 2 ]; then echo "usage: network_build.sh COMPILER NEW_PROGRAM" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
set --
for name in base/diag certify/cert_text core/wire core/declarations core/execution core/specs image/image image/core_ids image/core_types \
    learn/general/model learn/hidden_graph/data learn/real learn/readout learn/structured/affine learn/structured/beam \
    learn/structured/scalar learn/structured/attributes learn/structured_command/lstr_rows learn/structured_command/lstr_model; do
    set -- "$@" "$root/toolchain/$name"
done
for name in text clip edges feature graph; do set -- "$@" "$root/toolchain/learn/graph_command/lgra_$name"; done
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/graph_command/network_main.mkt" "$program" --host \
    --std "binary64 byte_index byte_writer bytes decimal directory fs hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8" -- "$@"
