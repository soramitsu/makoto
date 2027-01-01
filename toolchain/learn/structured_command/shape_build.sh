#!/bin/sh
# Build the checks of the scalar coordinates of a search and of a fit.
#   shape_build.sh COMPILER NEW_PROGRAM
set -eu
if [ "$#" -ne 2 ]; then echo "usage: shape_build.sh COMPILER NEW_PROGRAM" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
set --
for name in base/diag core/wire core/declarations core/execution core/specs image/image image/core_ids image/core_types \
    learn/evaluate_command/leval_types learn/evaluate_command/leval_json learn/package/lpkg_options \
    src/tokens src/lex learn/real learn/extrema/heap learn/records/branches learn/plane/report learn/geometry/forms learn/geometry/views; do set -- "$@" "$root/toolchain/$name"; done
for name in text number value json digest; do set -- "$@" "$root/toolchain/certify/cert_$name"; done
for name in print diag types spec flow profile body records graph items; do set -- "$@" "$root/toolchain/validate/val_$name"; done
for name in big heap types code eval sched body world state builtin exec run admit; do set -- "$@" "$root/toolchain/interp/int_$name"; done
for name in big/domain big/quotient big/curve big/line big/pool big/exact big/observations big/saved big/recorder \
    general/model general/ordered general/distinct general/write dynamic/element dynamic/layout dynamic/inputs dynamic/columns \
    writers/labels writers/row_layout writers/observe writers/tree_input records/panel records/record_core records/emit \
    training/ltrain_generate_values; do
    set -- "$@" "$root/toolchain/learn/$name"
done
for name in json wide shape options rows; do set -- "$@" "$root/toolchain/learn/minimize_command/lmin_$name"; done
for name in text dynamic records; do set -- "$@" "$root/toolchain/learn/graph_command/lgra_$name"; done
for name in read shape dynamic measure; do set -- "$@" "$root/toolchain/learn/numeric_command/lnum_$name"; done
for name in task rows outputs observe; do set -- "$@" "$root/toolchain/learn/structured_command/lstr_$name"; done
set -- "$@" "$root/toolchain/learn/general/general_pool" "$root/toolchain/learn/numeric_command/lnum_rows"
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/structured_command/shape_main.mkt" "$program" --host \
    --std "binary64 byte_index byte_writer bytes decimal directory float_shortest fs hex json json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8" -- "$@"
