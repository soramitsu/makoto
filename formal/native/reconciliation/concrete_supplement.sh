#!/bin/sh
# Compare Sail and C on the 483 instruction functions outside the main
# replay. Makoto selects the corpus and checks both live and archived
# observations.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: concrete_supplement.sh --arm DIR --packet DIR --effects DIR --joint DIR'
    echo '       --replay DIR (--archive DIR | --out DIR --build DIR --gmp DIR'
    echo '       --switch DIR --z3 FILE [--memo FILE])'
}
for word in "$@"; do
    case $word in --help|-h) usage; exit 0 ;; esac
done
# shellcheck source=concrete_host.sh
. "$here/concrete_host.sh"
data=$work/data
if [ -n "${CONCRETE_RUNS:-}" ]; then ln -s "$(realpath "$CONCRETE_RUNS")" "$work/readers/concrete_runs"; fi
runs() { proof_reader concrete_runs; "$reader" "$@"; }
if ! runs options "$@" >"$work/options.json"; then usage >&2; exit 2; fi
runs prepare "$work" "$work/options.json" >/dev/null
option() { jq -r --arg k "$1" '.[$k]//empty' "$work/options.json"; }
packet=$(option packet)
arm=$(option arm)
out=$(option out)

concrete_supplemented "$packet" "$arm"
concrete_plugin "$work/plugin.ml"
if [ -n "$out" ]; then
    joint_verify policy "$(option build)" "$stage"
    gmp=$(option gmp)
    program=$(concrete_link "$gmp" "$work/driver.c" supplement) || exit 1
    folder=${program%/*}
    feed "$data/cases.bin" "$folder" 600 ./trial bank.log >"$work/tmp/stdout" 2>"$work/tmp/stderr" ||
        proof_die 'native program failed'
    if [ -s "$work/tmp/stdout" ] || [ -s "$work/tmp/stderr" ]; then proof_die 'native diagnostics'; fi
    take "$folder/bank.log" "$data/direct.log" 33554432
    concrete_ram "$gmp" "$work/driver.c" "$data/cases.bin" "$data/direct.log" 483 "$data/c-memory.txt"
fi
proof_call "$work/bank" initial_bank requests "$data/direct.log" "$data/cases.bin"
if [ -n "$out" ]; then
    mkdir "$work/sail"
    concrete_stage "$packet" "$(option switch)" "$(option z3)" "$work/sail"
    root=$work/sail/arm-v9.4-a
    cp "$work/plugin.ml" "$root/concrete_sail.ml"
    cp "$work/bank" "$work/seeds.txt" "$root/"
    : >"$root/helpers"
    : >"$root/events"
    concrete_compare "$work/sail" "$(option memo)" concrete_sail.ml
    [ ! -s "$root/verdicts" ] || proof_die 'unexpected helper replay'
    take "$root/independent" "$data/independent.txt" 8388608
    take "$root/traffic" "$data/sail-memory.txt" 8388608
fi
mkdir "$work/variants"
concrete_calls "$packet" "$arm" "$data/direct.log" 483 "$work/variants/calls.sail" "$work/tmp/counts"
concrete_variants "$work/variants" supplement
rejected=$work/rejected.json
if [ -n "$out" ]; then
    rejected=$work/tmp/rejected.json
    concrete_types "$packet" "$(option switch)" "$(option z3)" "$work/variants" "$rejected"
fi
cp "$work/variants/calls.sail" "$data/"
jq -acS --slurpfile r "$rejected" '.rejected=$r[0]' "$work/tmp/counts" >"$work/abi.json"
proof_call "$work/tmp/memory" ram_trials validate "$data/c-memory.txt"
[ "$(jq -c '.[0]' "$work/tmp/memory")" = 966 ] || proof_die 'RAM trace population'
jq -acS '.[1]' "$work/tmp/memory" >"$work/memory.json"
runs finish "$work" "$work/options.json"
if [ -n "$out" ]; then
    mkdir -p -- "$(dirname "$out")"
    mkdir -- "$out"
    cp "$data/"* "$out/"
fi
finished=yes
