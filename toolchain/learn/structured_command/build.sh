#!/bin/sh
# Build the test program that trains models for graphs and trees.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
# NEW_TESTS runs the #[test] functions of all modules.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=$1
program=$2
tests=${3:-}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-structured.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Copy a module that shares its name with another one. Each further argument
# is a name that the copy uses and the name of that module here.
take() {
    from=$1 name=$2
    shift 2
    cp "$root/toolchain/$from.mkt" "$tmp/$name.mkt"
    for pair do
        sed "s/\\([^A-Za-z_0-9:]\\)${pair%=*}::/\\1${pair#*=}::/g" "$tmp/$name.mkt" > "$tmp/next"
        mv "$tmp/next" "$tmp/$name.mkt"
    done
    linked="$linked $tmp/$name"
}
linked=
# The general models have a network, a fit and a tree of their own.
take learn/general/fit general_fit
take learn/general/network general_network fit=general_fit
take learn/general/tree general_tree
take learn/general/boosted boosted tree=general_tree
take learn/general/bounded bounded tree=general_tree
take learn/general/general_search general_search fit=general_fit network=general_network tree=general_tree
take learn/length/tree length_tree
take learn/length/graph graph_length search=hidden_search
take learn/hidden_graph/search hidden_search
set --
for name in base/diag syntax/syn_ast syntax/syn_check syntax/syn_codes syntax/syn_format syntax/syn_lex syntax/syn_parse syntax/syn_unicode \
    core/wire core/declarations core/execution core/specs image/image image/core_ids image/core_types \
    learn/evaluate_command/leval_types learn/evaluate_command/leval_json learn/minimize_command/lmin_wide learn/minimize_command/lmin_shape learn/package/lpkg_options learn/package/lpkg_body \
    learn/numeric_command/lnum_read learn/numeric_command/lnum_shape learn/numeric_command/lnum_dynamic \
    src/tokens src/lex learn/emissions learn/extrema/heap learn/readout learn/real learn/records/branches; do set -- "$@" "$root/toolchain/$name"; done
for name in text number value json digest; do set -- "$@" "$root/toolchain/certify/cert_$name"; done
for name in big heap types code eval sched body world state builtin exec run; do set -- "$@" "$root/toolchain/interp/int_$name"; done
for name in general/model general/ordered general/parameters general/write hidden_fold/forest hidden_fold/train hidden_graph/data hidden_graph/network \
    sequence/decoder sequence/encoder sequence/fit sequence/handoff sequence/heads sequence/sequence sequence/trials stream/count stream/rows stream/stream \
    stop/guard stop/stop stop/terminal predicate/classify predicate/decision predicate/feedback predicate/predicate predicate/split \
    function/deadline function/expressions function/full function/function function/ordering function/program function/rules length/gate \
    structured/affine structured/attributes structured/beam structured/scalar dynamic/element dynamic/inputs dynamic/layout dynamic/columns \
    writers/labels writers/row_layout writers/observe writers/tree_input records/panel records/record_core records/emit; do
    set -- "$@" "$root/toolchain/learn/$name"
done
for name in text clip decision program handoff stream loop stop sequence units edges columns hidden outputs feature graph dynamic records; do set -- "$@" "$root/toolchain/learn/graph_command/lgra_$name"; done
for name in text rows model body tree scalar vector ranks outputs task json report inputs forest observe fit ending decoder fits custom fold graphs train; do
    set -- "$@" "$root/toolchain/learn/structured_command/lstr_$name"
done
# The copies have no blanks in their names.
# shellcheck disable=SC2086
sh "$root/toolchain/build-tool.sh" "$compiler" "$root/toolchain/learn/structured_command/train_main.mkt" "$program" ${tests:+--tests "$tests"} --host \
    --std "binary64 byte_index byte_writer bytes decimal directory float_shortest fs hex json json_object json_order json_string json_text json_value little_endian makoto_digest path sha256 unicode utf8" -- "$@" $linked
