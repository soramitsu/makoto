#!/bin/sh
# Exercise the exact teacher decision on validated Core signatures.
set -eu
[ "$#" -eq 1 ] || { echo 'usage: route-check.sh SEED' >&2; exit 2; }
case $1 in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-route.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export OPTIMIZE=${OPTIMIZE:--O0} XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp"
modules=toolchain/base/diag
add() {
    prefix=toolchain/$1
    shift
    for name do modules="$modules $prefix$name"; done
}
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items asm
add interp/int_ big heap types code eval sched body world state builtin exec run admit
add certify/cert_ text value number json
add learn/evaluate_command/leval_ types json cells pure layout
add learn/training/ ltrain_route
standard='binary64 byte_index byte_writer bytes decimal float_shortest hex json json_object
    json_string json_text json_value little_endian sha256 unicode utf8'
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" toolchain/learn/training/ltrain_route_test.mkt "$tmp/run" --std "$standard" -- $modules
"$tmp/run"
echo 'Learn teacher routing passed'
