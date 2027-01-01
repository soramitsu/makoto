#!/bin/sh
# Build the program that shows the features of records with links.
#   records_build.sh COMPILER NEW_PROGRAM
set -eu
if [ "$#" != 2 ]; then echo "usage: records_build.sh COMPILER NEW_PROGRAM" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
set --
add() { # DIRECTORY PREFIX NAME ...
    prefix=$root/toolchain/$1/$2
    shift 2
    names=$*
}
for group in "base '' diag" "certify cert_ text number value json digest" "core '' wire declarations execution specs" \
    "image '' image core_ids core_types" "validate val_ print diag types spec flow profile body records graph items" \
    "interp int_ big heap types code eval sched body world state builtin exec run report show admit" \
    "learn/dynamic '' element layout columns" "learn/general '' ordered" "src '' tokens lex" "learn/evaluate_command leval_ types json" "learn/minimize_command lmin_ wide shape" \
    "learn/writers '' labels row_layout observe tree_input" "learn/records '' branches panel record_core emit" "learn/numeric_command lnum_ read" \
    "learn/structured_command lstr_ task rows outputs observe" "learn/graph_command lgra_ text dynamic records"; do
    eval "add $group"
    for name in $names; do set -- "$@" "$prefix$name"; done
done
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/graph_command/records_main.mkt" "$program" --host \
    --std "binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8" -- "$@"
