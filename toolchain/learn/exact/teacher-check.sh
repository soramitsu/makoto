#!/bin/sh
# Exercise adaptive fitting with checked Core and the package interpreter.
set -eu
[ "$#" = 1 ] || { echo 'usage: teacher-check.sh SEED' >&2; exit 2; }
case "$1" in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-teacher.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp"
modules="toolchain/base/diag"
add() {
    prefix=$1
    shift
    for name do modules="$modules toolchain/$prefix$name"; done
}
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items asm
add interp/int_ big heap types code eval sched body world state builtin exec run admit normal model
add certify/cert_ text value number json digest
add learn/big/ domain quotient index
add learn/evaluate_command/leval_ types json cells file rows table pure layout execute
add learn/ general/distinct extrema/heap
add learn/exact/ sampler options features models ratio interval linear minimax basis compact fitting cuts segments \
    planes planes_tree search lex_request lex_formula lex_miss lex_partition lex_observed lex_draw \
    lex_anchors lex_anchors_tests lex_oracle lex_oracle_tests lex_collect lex_collect_tests \
    refine lex_queries lex_adaptive lex_adaptive_tests
printf 'fn main() {}\n' > "$tmp/main.mkt"
export OPTIMIZE=${OPTIMIZE:--O0}
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" "$tmp/main.mkt" "$tmp/teacher" --tests "$tmp/tests" --host \
    --std 'binary64 byte_index byte_pool byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_value json_object json_text json_string little_endian path sha256 unicode utf8' -- $modules
cd "$tmp"
printf '%s\n' '[10,9,8,7,6,0,5,4,3,2,1]' >rows.json
printf '%s\n' '[1,2,"01"]' >duplicate.json
"$tmp/tests"
echo 'Exact teacher sampling and adaptive fitting passed'
