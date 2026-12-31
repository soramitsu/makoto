# Inputs and native runs of the closure comparisons. Source this file with
# `here` set to the reconciliation directory. It loads concrete_host.sh.
# opt_packet, opt_arm, opt_effects and opt_concrete name the evidence, and
# opt_build and opt_gmp the build. Observations go to $data.
# shellcheck shell=sh source=concrete_host.sh
. "$here/concrete_host.sh"
data=$work/data
execution=0bcadc7377ef5e99b2a23378bee2ac8a02a3a767d8f4cb17ff07084a77218f60
atomic=8a317d898a5abe97fda78fac47930441ed44e797c4cf72766379c3bc5f121505
closure_replayed=536f2bd351763b9fe0d3bee488bdbf6f082b178dbe05496a0ff1d83007c348bc
closure_supplement=51ad63a35145c56f4ffa1b0dfc6ae71a5a62d012a94355035d894b5c182b9fb3

# The driver restores every register and calls the selected functions.
generate() {
    concrete_model "$opt_packet" "$opt_arm"
    take "$opt_effects/values/targets.json" "$work/programs.json" 67108864 "$concrete_programs"
    concrete_signatures "$opt_arm" "$work/signatures.json"
    [ "$(jq length "$work/signatures.json")" = 2573 ] || proof_die 'signature count'
    jq -acS keys "$work/signatures.json" >"$work/names.json"
    concrete_rows "$work/names.json" "$work/programs.json" "$work/rows.json" any
    concrete_trace direct "$work/rows.json" "$work/direct.c"
    proof_call "$work/tmp/schema" concrete_abi bank-schema "$stage/types.c" "$stage/source.sail"
    jq -acS '.targets=2573' "$work/tmp/schema" >"$work/projection"
    jq -acS . "$here/initial_bank/modes.json" >"$work/modes.json"
    proof_call "$work/tmp/full" initial_bank full "$work/direct.c" "$stage/armv9.c" "$stage/source.sail" \
        "$work/projection" "$here/closure_run.c"
    proof_split "$work/tmp/full" "$work/tmp/keys" "$work/driver.c"
    json "$work/keys.json" "\$1" "$work/tmp/keys"
}

# The sequences follow from the calls and memory of both earlier replays.
prepare() {
    concrete_requests supplement "$work/rows.json" "$work/direct.bin"
    set --
    for name in replay supplement; do
        folder=$opt_concrete/$name
        pin=$closure_supplement
        [ "$name" != replay ] || pin=$closure_replayed
        take "$folder/report.json" "$work/tmp/earlier" 1048576 "$pin"
        mkdir "$work/$name"
        for file in direct.log cases.bin c-memory.txt; do
            pin=$(proof_value "$work/tmp/earlier" "/files/$file")
            take "$folder/$file" "$work/$name/$file" 67108864 "$pin"
            set -- "$@" "$work/$name/$file"
        done
    done
    proof_call "$work/requests.json" closure_trials plan "$work/names.json" "$work/direct.bin" "$@"
}

# requests.json holds the calls, the sequences and the initial memory.
wired() {
    json "$work/wire.json" "[\$1/0,\$1/1,\$1/2]" "$work/requests.json"
    json "$work/pair.json" "[\$1/0,\$1/1]" "$work/requests.json"
    json "$work/schedule.json" "\$1/1" "$work/requests.json"
    json "$work/image.json" "\$1/2" "$work/requests.json"
    proof_call "$work/inputs" closure_trials wire "$work/wire.json" "$work/modes.json"
}

# The initial memory and the plugin of the Sail interpreter.
sail_inputs() {
    proof_call "$work/image.txt" closure_trials image "$work/image.json"
    concrete_plugin "$work/tmp/plugin"
    proof_call "$work/plugin.ml" closure_trials plugin "$work/tmp/plugin" "$here/closure_state.ml"
}

# 528 decoded atomic instructions from the initial registers of execute.
atomic_inputs() {
    generate
    proof_call "$work/tmp/atomic" atomic_trials driver "$work/driver.c" "$here/atomic_trials/Invoke.c.in"
    mv "$work/tmp/atomic" "$work/driver.c"
    proof_call "$work/tmp/corpus" atomic_trials corpus
    head -n 1 "$work/tmp/corpus" >"$data/cases.json"
    tail -n +2 "$work/tmp/corpus" >"$work/requests.json"
    wired
}

observer() {
    concrete_observer "$work/tmp/observer"
    proof_call "$1" closure_trials observe "$work/tmp/observer" "$here/closure_trials/Observer.c.in"
}

# Run the unmodified program, then the same link with the RAM observer.
compiled() {
    joint_verify policy "$opt_build" "$stage"
    # A plain assignment keeps the status of a refusal.
    program=$(concrete_link "$opt_gmp" "$work/driver.c" native)
    folder=${program%/*}
    concrete_run "$folder" ./trial "$work/tmp/stdout" "$work/inputs" plain
    if [ -s "$work/tmp/stdout" ] || [ -s "$work/tmp/stderr" ]; then noticed 'C diagnostics'; fi
    take "$folder/plain" "$work/plain" 536870912
    observer "$folder/rts.c"
    observed=$(joint_link_trial "$folder" "$opt_gmp" observed)
    concrete_run "$folder" "$observed" "$data/native.txt" "$work/inputs" observed.txt
    [ ! -s "$work/tmp/stderr" ] || noticed 'observer changed bank'
    unchanged "$folder/observed.txt" "$work/plain" 'observer changed bank'
    rm -rf "$folder"
    sha "$work/plain" >"$work/native"
}

# The initial registers and the changes of each sequence.
reduced() {
    proof_call "$work/tmp/reduced" closure_trials reduce "$work/pair.json" "$work/modes.json" \
        "$work/keys.json" "$work/plain"
    rm "$work/plain"
    concrete_zero "$work/tmp/reduced" "$data/seeds.txt" "$data/bank.txt"
}
