#!/bin/sh
# build.sh [--measure | --fit] SEED NEW_PROGRAM [NEW_TESTS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tool=$(CDPATH='' cd "$here/../.." && pwd -P)
general=$here/../general
records=$here/../records
main=study
case ${1:-} in
    --measure) main=measure; shift ;;
    --fit) main=learn; shift ;;
esac
case $# in
    2) set -- "$1" "$here/$main.mkt" "$2" ;;
    3) set -- "$1" "$here/$main.mkt" "$2" --tests "$3" ;;
    *) exit 2 ;;
esac
std='bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs makoto_digest'
if [ "$main" = learn ]; then std="$std binary64"; fi
if [ "$main" != study ]; then std="$std json_order"; fi
set -- "$@" --std "$std"
set -- "$@" -- "$here/inputs" "$here/element" "$here/layout" "$general/ordered"
case $main in
    measure)
        exec sh "$here/../writers/build-core.sh" "$@" "$here/batch" "$here/run_columns" \
            "$here/../writers/tree_input" "$records/record_core" "$records/branches" "$records/panel" \
            "$tool/src/lex" "$tool/src/tokens" ;;
    learn)
        set -- "$@" "$records/branches" "$records/panel" "$records/emit"
        set -- "$@" "$here/batch" "$here/splice" "$here/readout" "$here/readout_tests" "$here/../real" "$here/../extrema/heap"
        for part in model parameters parameter_tests fit network tree bounded boosted distinct write general_search; do
            set -- "$@" "$general/$part"
        done
        builder=$tool/build-tool.sh ;;
    study)
        set -- "$@" "$here/run_columns" "$here/source" "$here/matrix" "$here/input_tests"
        builder=$here/../writers/build-core.sh ;;
esac
exec sh "$builder" "$@" "$here/columns" "$tool/src/lex" "$tool/src/tokens"
