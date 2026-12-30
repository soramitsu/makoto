#!/bin/sh
# Compare direct Sail and C calls of 2,090 instruction functions, check
# their Sail types, or prove the recorded RAM traffic.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: concrete_replay.sh --packet DIR --arm DIR --joint DIR --effects DIR'
    echo '       (--archive DIR | --out DIR --switch DIR --z3 FILE --build DIR --gmp DIR [--memo FILE])'
    echo '       concrete_replay.sh --run-arguments --packet DIR --arm DIR --replay DIR'
    echo '       (--archive DIR | --out DIR --switch DIR --z3 FILE)'
    echo '       concrete_replay.sh --run-ram --memory FILE (--archive DIR | --out DIR --lean-bin DIR)'
}
for word in "$@"; do
    case $word in --help|-h) usage; exit 0 ;; esac
done
# shellcheck source=concrete_host.sh
. "$here/concrete_host.sh"
data=$work/data
if [ -n "${CONCRETE_EVENTS:-}" ]; then ln -s "$(realpath "$CONCRETE_EVENTS")" "$work/readers/concrete_events"; fi
events() { proof_reader concrete_events; "$reader" "$@"; }
if ! events options "$@" >"$work/options.json"; then usage >&2; exit 2; fi
option() { jq -r --arg k "$1" '.[$k]//empty' "$work/options.json"; }
opt_out=$(option out)
opt_archive=$(option archive)
opt_lean_bin=$(option lean-bin)
packet=$(option packet)
arm=$(option arm)

ram() {
    plan=$here/ram_trials/proof.json
    pin=$(proof_value "$plan" /memory)
    take "$(option memory)" "$data/memory.txt" 1048576 "$pin"
    proof_call "$work/generated" ram_trials proof "$data/memory.txt" "$here/ram_trials/Rows.lean.in"
    mkdir "$work/sources" "$work/edits"
    proof_split "$work/generated" "$work/tmp/first" "$work/tmp/rest"
    tr -d '\n' <"$work/tmp/first" >"$work/stats.json"
    proof_split "$work/tmp/rest" "$work/tmp/spans" "$work/sources/ConcreteRamRows.lean"
    jq -acS . "$work/tmp/spans" >"$data/spans.json"
    order=$(jq -r '.files[]' "$plan")
    for name in $order; do cp "$here/$name.lean" "$work/sources/"; done
    edits=$(jq -r '.edits[]' "$plan")
    set -- "$data/memory.txt"
    for name in $edits; do
        proof_call "$work/edits/$name" ram_trials "$name" "$data/memory.txt"
        set -- "$@" "$work/edits/$name"
    done
    if [ -n "$opt_archive" ]; then take "$opt_archive/execution.txt" "$data/execution.txt" 4096
    else
        lean=$(CDPATH='' cd -- "$opt_lean_bin" && pwd -P) || exit 1
        concrete_runner "$work/sources" "$order ConcreteRamRows" "$here/ConcreteRamRunner.lean" \
            "$data/execution.txt" "$@"
    fi
    shift
    jq -acS . "$plan" >"$work/plan.json"
    proof_call "$work/info" concrete_events ram "$data/memory.txt" "$data/execution.txt" "$work/stats.json" \
        "$work/plan.json" "$@"
    jq -r --slurpfile s "$work/stats.json" \
        '"\(.rows) rows, \(.spans) spans, {\([$s[0].counts|to_entries[]|"'\''\(.key)'\'': \(.value)"]|join(", "))}"' \
        "$work/info"
    proof_place "$here/ConcreteRamRunner.lean" ConcreteRamRunner.lean
    pin=$(proof_value "$plan" /report)
    concrete_seal "$pin" "$work/info" "$plan" false "$work/sources"
}

arguments() {
    concrete_calls "$packet" "$arm" "$work/direct.log" 2090 "$work/variants/calls.sail" "$work/tmp/counts"
    concrete_variants "$work/variants" vector-length register lane matrix width
    jq -acS . "$work/tmp/counts" >"$work/abi.json"
    [ -z "$opt_out" ] || concrete_types "$packet" "$(option switch)" "$(option z3)" "$work/variants" \
        "$work/rejected.json"
}

# Bind the generated cases to Clang, the RAM recorder and Sail.
observe() {
    concrete_replayed "$packet" "$arm" "$(option effects)"
    concrete_observer "$work/observer.c"
    concrete_plugin "$work/plugin.ml"
    [ -z "$opt_out" ] || compiled
    proof_call "$work/bank" initial_bank suite "$data/direct.log" "$data/cases.bin"
    [ -z "$opt_out" ] || interpreted
    proof_call "$work/tmp/memory" ram_trials validate "$data/c-memory.txt"
    [ "$(jq -c '.[0]' "$work/tmp/memory")" = 4180 ] || proof_die 'RAM trace population'
    jq -acS '.[1]' "$work/tmp/memory" >"$work/memory.json"
}

# The recorder has the unchanged model and the probes in one object.
compiled() {
    joint_verify policy "$(option build)" "$stage"
    gmp=$(CDPATH='' cd -- "$(option gmp)" && pwd -P) || exit 1
    direct=$(concrete_link "$gmp" "$work/direct.c" direct) || exit 1
    folder=${direct%/*}
    cat "$stage/armv9.c" "$work/probes.c" >"$folder/merged.c"
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json")
    (
        cd "$folder" &&
            /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c merged.c || exit 1
        # The source names contain no spaces.
        # shellcheck disable=SC2086
        /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -Wl,-reproducible $sources merged.o \
            -L "$gmp/lib" -lgmp -lz -o recorder
    ) || proof_die 'recorder link failed'
    launch "$folder" ./trial plain "$data/direct.log"
    launch "$folder" ./recorder pairs "$data/paired.log"
    rm "$folder/merged.c" "$folder/merged.o"
    seeds=$(concrete_link "$gmp" "$work/seed.c" seeds) || exit 1
    (ulimit -t 30 && exec "$seeds") >"$data/seeds.txt" 2>"$work/reason" || proof_die 'initial state program failed'
    [ ! -s "$work/reason" ] || proof_die 'unexpected initial state diagnostics'
    concrete_ram "$gmp" "$work/direct.c" "$data/cases.bin" "$data/direct.log" 2090 "$data/c-memory.txt"
}

launch() {
    code=0
    # shellcheck disable=SC2002
    cat "$data/cases.bin" | (cd "$1" && ulimit -t 900 && exec "$2" "$3") >"$work/tmp/stdout" 2>"$work/tmp/stderr" ||
        code=$?
    if [ "$code" != 0 ] || [ -s "$work/tmp/stdout" ] || [ -s "$work/tmp/stderr" ]; then
        proof_die "model diagnostics $code $(head -c 500 "$work/tmp/stderr") $(head -c 500 "$work/tmp/stdout")"
    fi
    take "$1/$3" "$4" 67108864
}

interpreted() {
    proof_call "$work/tmp/suite" concrete_events suite "$work/keys.json" "$data/direct.log" "$data/paired.log"
    echo 'All native links agree. Running the Sail interpreter.'
    mkdir "$work/sail"
    concrete_stage "$packet" "$(option switch)" "$(option z3)" "$work/sail"
    root=$work/sail/arm-v9.4-a
    tail -n +2 "$work/tmp/suite" >"$root/events"
    cp "$work/plugin.ml" "$root/concrete_sail.ml"
    cp "$work/bank" "$data/seeds.txt" "$root/"
    cp "$data/helpers.txt" "$root/helpers"
    concrete_compare "$work/sail" "$(option memo)" concrete_sail.ml
    take "$root/verdicts" "$data/verdicts.txt" 8388608
    take "$root/independent" "$data/independent.txt" 8388608
    take "$root/traffic" "$data/sail-memory.txt" 8388608
}

if [ -n "$(option run-ram)" ]; then ram; finished=yes; exit 0; fi
mkdir "$work/variants"
events prepare "$work" >/dev/null
if [ -n "$(option run-arguments)" ]; then arguments; else observe; fi
events finish "$work"
if [ -n "$opt_out" ]; then
    mkdir -p -- "$(dirname "$opt_out")"
    mkdir -- "$opt_out"
    cp "$data/"* "$opt_out/"
fi
if [ -z "$(option run-arguments)" ]; then
    echo 'Matched 4,180 executions, 70,336 calls, 8,666 RAM accesses and 2,103 negative controls.'
fi
finished=yes
