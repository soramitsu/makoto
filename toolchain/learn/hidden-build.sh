#!/bin/sh
# Translate once. Optionally build the module tests from the same input.
set -eu
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ] || [ ! -x "$1" ]; then
    echo "usage: $0 SEED graph|fold|outputs|length|structured|sequence|stream|stop|predicate|function|generalize|writers|tree_budget|boosted|induction_ranking|audit_labels|counterexamples|memory|action BENCHMARK [TESTS]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-hidden.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
seed=$1
study=$2
standard=''
case $study in
    graph) entry="$here/hidden_graph/study.mkt" ;;
    fold) entry="$here/hidden_fold/study.mkt" ;;
    outputs) entry="$here/structured_outputs.mkt" ;;
    length) entry="$here/length/study.mkt" ;;
    structured) entry="$here/structured/study.mkt"; standard=binary64 ;;
    sequence) entry="$here/sequence/study.mkt" ;;
    stream) entry="$here/stream/study.mkt" ;;
    stop) entry="$here/stop/study.mkt" ;;
    predicate) entry="$here/predicate/study.mkt" ;;
    function) entry="$here/function/study.mkt" ;;
    generalize) entry="$here/function/generalize.mkt" ;;
    writers) entry="$here/writers/study.mkt"; standard='bytes decimal' ;;
    tree_budget) entry="$here/trees/study.mkt"; standard=binary64 ;;
    boosted) entry="$here/boosted/study.mkt"; standard=binary64 ;;
    induction_ranking) entry="$here/induction/study.mkt"; standard='sha256 bytes decimal json' ;;
    audit_labels) entry="$here/induction/labels.mkt" ;;
    counterexamples) entry="$here/induction/multiple.mkt" ;;
    memory) entry="$here/memory/study.mkt"; standard='bytes utf8 json_string json hex little_endian byte_writer' ;;
    action) entry="$here/action/study.mkt" ;;
    *) echo "unknown hidden benchmark $2" >&2; exit 2 ;;
esac
shift 2
for path do
    if [ -e "$path" ] || [ -L "$path" ]; then
        echo "refusing to replace $path" >&2
        exit 1
    fi
done
if [ "$#" = 2 ] && [ "$1" = "$2" ]; then
    echo "benchmark and tests need separate outputs" >&2
    exit 1
fi
cp "$entry" "$tmp/main.mkt"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$tmp/main.mkt")
for name in $modules; do
    case $study:$name in
        writers:lex) cp "$root/toolchain/src/lex.mkt" "$tmp/"; continue ;;
        writers:int_big|writers:int_heap) cp "$root/toolchain/interp/$name.mkt" "$tmp/"; continue ;;
        writers:core_ids) cp "$root/toolchain/image/core_ids.mkt" "$tmp/"; continue ;;
        writers:vertices|writers:vertex_cases|writers:labels)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:graph_math|writers:graph_input|writers:graph_plan|writers:propagation|writers:graph_writer)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:graph_cases|writers:graph_records|writers:pool_cases)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:fold_plan|writers:fold_math|writers:fold_writer|writers:fold_cases|writers:node_rows|writers:tree_cases)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:counts|writers:subtrees|writers:length_record|writers:count_cases|writers:postorder|writers:direct)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:threshold|writers:rollout|writers:affine|writers:blocks|writers:stamped|writers:materialize|writers:loops|writers:loop_cases)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        writers:bindings|writers:record|writers:source|writers:lookup|writers:plan|writers:writer_tests|writers:probes)
            cp "$here/writers/$name.mkt" "$tmp/"; continue ;;
        action:action|action:selection|action:support) cp "$here/action/$name.mkt" "$tmp/"; continue ;;
        action:*) cp "$here/trees/$name.mkt" "$tmp/"; continue ;;
        memory:*) cp "$here/memory/$name.mkt" "$tmp/"; continue ;;
        induction_ranking:timing) ;;
        induction_ranking:*|audit_labels:*|counterexamples:*) cp "$here/induction/$name.mkt" "$tmp/"; continue ;;
        boosted:ensemble|boosted:reference|boosted:size|boosted:sensors|boosted:trials)
            cp "$here/boosted/$name.mkt" "$tmp/"; continue ;;
        boosted:real|tree_budget:real) ;;
        boosted:*|tree_budget:*) cp "$here/trees/$name.mkt" "$tmp/"; continue ;;
    esac
    case $name in
        readout|timing|real|emissions) cp "$here/$name.mkt" "$tmp/" ;;
        forest|root_tests|train) cp "$here/hidden_fold/$name.mkt" "$tmp/" ;;
        gate|graph|graph_tests|tree) cp "$here/length/$name.mkt" "$tmp/" ;;
        heap) cp "$here/extrema/heap.mkt" "$tmp/" ;;
        affine|attributes|attribute_checks|beam|scalar|scalar_checks|fold) cp "$here/structured/$name.mkt" "$tmp/" ;;
        program|ordering|deadline|expressions|rules|full|function|workloads|function_tests|trajectory_tests|holdouts|bench)
            cp "$here/function/$name.mkt" "$tmp/" ;;
        decision|split|observations|feedback|predicate|classify|predicate_tests|coverage)
            cp "$here/predicate/$name.mkt" "$tmp/" ;;
        guard|terminal|stop|teachers|stop_tests) cp "$here/stop/$name.mkt" "$tmp/" ;;
        count|rows|stream|cases|stream_tests) cp "$here/stream/$name.mkt" "$tmp/" ;;
        encoder|enc_tests|decoder|heads|fit|sequence|trials|dense|training_tests|handoff|report|fixtures)
            cp "$here/sequence/$name.mkt" "$tmp/" ;;
        *) cp "$here/hidden_graph/$name.mkt" "$tmp/" ;;
    esac
done
# shellcheck disable=SC2086
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/study.c"
build() {
    out=$1
    shift
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/study.c" -o "$out"
}
build "$1"
if [ "$#" = 2 ]; then build "$2" -DMAKOTO_TEST; fi
