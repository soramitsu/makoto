#!/bin/sh
# Assemble the standalone table publication test with the package interpreter.
set -eu
[ "$#" = 2 ] || { echo "usage: publish-build.sh SEED PROGRAM" >&2; exit 2; }
case "$1" in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
case "$2" in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$(dirname "$0")/../../.."
export OPTIMIZE=${OPTIMIZE:--O0}
modules="toolchain/base/diag toolchain/prove/pv_pretty"
add() {
    prefix=$1
    shift
    for name do modules="$modules toolchain/$prefix$name"; done
}
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items
add interp/int_ big heap types code eval sched body world state builtin exec run admit
add certify/cert_ codes digest files manifest names policy report schema semver sources text toml value number json
add sources/src_ git graph lock object strict toml control
add commands/cmd_ lessons report record replace graph
add learn/package/lpkg_ snapshot publish scratch
add learn/big/ domain quotient index
add learn/evaluate_command/leval_ types json cells file rows table pure layout execute
add learn/ general/distinct extrema/heap
add learn/exact/ sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_request lex_formula lex_division lex_result lex_render lex_columns \
    lex_miss lex_partition lex_observed lex_samples lex_examples lex_select lex_coverage lex_probe \
    lex_heads lex_empirical lex_summary lex_report lex_verify lex_package lex_evidence lex_plan lex_publish lex_gate_test lex_noise_test
# The module names above contain no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" toolchain/learn/exact/publish_test.mkt "$out" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json json_value json_object json_text json_string little_endian path sha256 unicode utf8' -- $modules
