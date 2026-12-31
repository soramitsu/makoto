# shellcheck shell=sh
# The reset-to-MOPS trials of both joint builds. integrated_proof.sh and
# runtime_replay.sh use them. Source this file after effect_host.sh. It
# defines the functions below and the paths of the two plans. Each function
# stops the (sub)shell at a failed step.
#
#   memory_plans             the two pinned plans. Call this first.
#   memory_tables            opcodes, handlers and setup rows in $stage
#   memory_source OUTPUT MODEL TEMPLATE
#                            the observer for one model
#   memory_observer OUTPUT RTS
#                            the observer for the accesses of rts.c
#   memory_requests          programs, expected states and jobs
#   memory_link KIND DIR     both programs of one build
#   memory_linked KIND       they are the recorded ones
#   memory_replies           run and compare every job
#   memory_blobs DIR         the files that the archive records
#   memory_equations DIR     the setup and continuation modules
#   memory_reply OUTPUT MODE FILE...
#                            one step of memory_receipt
#
# The caller sets
#   stage        the directory in which joint_stage has prepared the builds
#   data         the directory of the new archive with driver.c and observer.c
#                (memory_link, memory_requests)
#   model, spans the combined source and its definition index
#   opt_effects  the parent of the MOPS archive, unless $parent/mops exists
#   opt_gmp      the GMP prefix (memory_link)
# memory_replies runs $work/links/KIND/clean and $work/links/KIND/monitored
# for the two kinds combined and policy. The calls may be repeated.

memory=$here/memory_receipt/profile.json
choices=$here/choice_trials/choices.json

memory_plans() {
    take "$memory" "$work/plan" 16384 824fa6f14e090512d1bcb72e40c840423845531dd7a581ab17a7da9270bd4cb3
    take "$here/overlap_choices/claims.json" "$work/plan" 65536 "$(proof_value "$memory" /claims)"
    rm "$work/plan" || exit 1
}

# memory_reply OUTPUT MODE FILE... calls the reader of the memory trials.
memory_reply() {
    memory_output=$1
    memory_mode=$2
    shift 2
    proof_call "$memory_output" memory_receipt "$memory_mode" "$memory" "$@"
}

# Compare both dispatchers for the load and store group and follow every
# MOPS opcode to its handler. Leave labels, words, effects, resume and
# choices in $stage and the setup rows of the four handlers.
memory_tables() {
    # The joint proof has loaded this parent before.
    [ -d "$parent/mops" ] || proof_pinned mops "$opt_effects/mops" "$(proof_value "$choices" /report)"
    sail=$(source_file src/instrs64.sail) || exit 1
    decoder_clauses "$stage"
    decoder_unit "$stage/group" A64_LoadStore "$spans" "$model"
    decoder_unit "$stage/root" A64 "$spans" "$model"
    proof_json "$stage/dispatch" /0/A64_LoadStore >"$stage/load" || exit 1
    json "$stage/request" '[$1,$2/0,$3/1/A64_LoadStore,$2/1,$3/2/A64,$4/0,$4/1]' "$stage/load" \
        "$stage/group" "$stage/dispatch" "$stage/root"
    memory_reply "$stage/routes" routes "$stage/request"
    jq -c '[.[].target|select(contains("mcpymset"))]|unique' "$stage/load" >"$stage/names" || exit 1
    proof_call "$stage/decoders" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/reply" mops_dispatch labels "$sail" "$stage/load" "$parent/mops/sites.json" \
        "$stage/decoders"
    proof_json "$stage/reply" /0 >"$stage/labels" || exit 1
    proof_json "$stage/reply" /1 >"$stage/selectors" || exit 1
    proof_call "$stage/opcodes" mops_trials opcodes "$stage/selectors"
    proof_call "$stage/words" mops_dispatch paths "$stage/routes" "$stage/load" "$stage/selectors" "$stage/opcodes"
    proof_call "$stage/names" mops_dispatch names
    proof_call "$stage/helpers" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/choices" mops_dispatch choices "$(source_file src/mem.sail)" \
        "$(source_file src/stubs.sail)" "$stage/helpers" "$model"
    memory_setup
}

memory_setup() {
    proof_json "$choices" /targets >"$stage/names" || exit 1
    [ "$(archive_answer count "$stage/names")" = 4 ] || proof_die 'expected four MOPS handlers'
    proof_call "$stage/handlers" joint_build bodies "$stage/names" "$spans" "$model"
    mkdir "$stage/setup" || exit 1
    i=0
    for kind in cpy cpyf set setg; do
        row=$stage/setup/$i
        target=$(proof_value "$choices" "/targets/$i") || exit 1
        proof_call "$row.sail" mops_dispatch function "$target" "$sail"
        proof_call "$row.source" mops_setup source "$kind" "$row.sail"
        proof_call "$row.c" json_packets text "$stage/handlers" "/$target"
        proof_call "$row.extract" mops_setup extract "$kind" "$row.c"
        proof_call "$row.evaluate" mops_setup evaluate "$kind" "$row.c"
        json "$row.first" '{"source":$1/0}' "$row.source"
        json "$row.second" '{"source":$1/1}' "$row.source"
        proof_call "$row.effect" json_packets merge "$row.extract" "$row.first"
        proof_call "$row.gate" json_packets merge "$row.evaluate" "$row.second"
        i=$((i+1))
    done
    archive_answer array "$stage"/setup/*.effect >"$stage/effects" || exit 1
    archive_answer array "$stage"/setup/*.gate >"$stage/resume" || exit 1
}

# memory_equations DIR renders the setup and continuation modules.
memory_equations() {
    proof_call "$1/IntegratedMemoryExtracted.lean" mops_setup setup-lean "$stage/effects" \
        "$here/mops_setup/IntegratedMemoryExtracted.lean.in"
    proof_call "$1/IntegratedMemoryGate.lean" mops_setup gate-lean "$stage/resume" \
        "$here/mops_setup/IntegratedMemoryGate.lean.in"
}

# memory_source OUTPUT MODEL TEMPLATE writes an observer for one model.
memory_source() {
    model_layout "$2" "$1.abi"
    proof_call "$1" mops_observer driver "$here/mops_observer/$3" "$1.abi" "$2"
    rm "$1.abi" || exit 1
}

memory_observer() { proof_call "$1" mops_observer instrument "$here/mops_observer/access.c.in" "$2"; }

# memory_requests generates the reset-to-MOPS programs with the expected
# states. It leaves packet, header, trials, report and jobs in $stage and
# the Lean table of the observations in $data.
memory_requests() {
    proof_call "$stage/packet" mops_trials generate "$stage/selectors" "$stage/words"
    memory_reply "$stage/reply" prepare "$stage/packet"
    parts "$stage/reply" "$stage/header" "$data/IntegratedMemoryObserved.lean"
    proof_json "$stage/header" /1/trials >"$stage/trials" || exit 1
    proof_json "$stage/header" /2 >"$stage/report" || exit 1
    proof_json "$stage/header" /3 >"$stage/jobs" || exit 1
}

# memory_link KIND DIR links the clean and the monitored observer with the
# checked build in DIR. $stage/linked has the digests of both programs.
memory_link() {
    folder=$work/links/$1
    mkdir -p "$folder" || exit 1
    program=$(joint_link "$1" "$opt_gmp" "$data/driver.c" "$2" "$folder") || exit 1
    mv "$program" "$folder/clean" || exit 1
    memory_observer "$stage/observer" "$stage/lib/rts.c"
    cmp -s "$stage/observer" "$data/observer.c" || proof_die 'observer drift'
    cp "$data/observer.c" "$folder/rts.c" || exit 1
    program=$(joint_link_trial "$folder" "$opt_gmp" monitored) || exit 1
    clean=$(sha "$folder/clean") || exit 1
    monitored=$(sha "$program") || exit 1
    printf '{"clean":"%s","monitored":"%s"}\n' "$clean" "$monitored" >"$stage/linked" || exit 1
}

# memory_linked KIND compares the last two links with the recorded ones.
memory_linked() {
    json "$stage/expected" "\$1/links/$1" "$memory"
    cmp -s "$stage/linked" "$stage/expected" || proof_die "different native link $(show "$stage/linked")"
}

# Run each planned request against its pair of links. A failed launch is
# reported only when no earlier reply differs. A wrong reply or an error
# status of a program ends with $refusal_status if a caller sets it.
memory_replies() {
    listed '.[]|"\(.[0]) \(.[1]) \(.[2])"' "$stage/jobs" >"$stage/schedule.jobs"
    awk '{printf "%05d %s\n",NR-1,$0}' "$stage/schedule.jobs" >"$stage/schedule" || exit 1
    rm -rf "$work/replies" || exit 1
    mkdir "$work/replies" || exit 1
    xargs -n 4 -P 3 sh -c '
        cd "$1/replies" || exit 255
        tail -c "+$(($5+1))" "$2" | head -c "$(($6-$5))" >"$3.input" || exit 255
        [ "$(wc -c <"$3.input")" -eq "$(($6-$5))" ] || exit 255
        for name in monitored clean; do
            program=$1/links/$4/$name
            code=0
            cat "$3.input" | if [ "$name" = clean ]; then (ulimit -t 5; exec "$program")
            else (ulimit -t 5; exec "$program" "$3.events"); fi >"$3.$name" 2>"$3.error" || code=$?
            if [ "$code" != 0 ] || [ -s "$3.error" ]; then
                echo "$name $code" >"$3.failed" || exit 255
                exit 0
            fi
        done' sh "$work" "$stage/packet" <"$stage/schedule" || proof_die 'incomplete memory trials'
    count=$(wc -l <"$stage/schedule") || exit 1
    count=$((count))
    failure=
    for name in "$work"/replies/*.failed; do
        [ -e "$name" ] || break
        failure=$name
        count=${name##*/}
        count=$(printf '%s' "${count%.failed}" | sed 's/^0*//') || exit 1
        count=${count:-0}
        break
    done
    proof_call "$stage/replies" joint_sites frames "$work/replies" "$count" clean monitored events
    memory_compare
    [ -z "$failure" ] || memory_failed
}

# memory_failed reports the program that ended with an error or a
# diagnostic, in the words of the earlier host.
memory_failed() {
    read -r name code <"$failure" || exit 1
    [ "$code" -le 128 ] || code=$((128-code))
    proof_call "$stage/message" trial_traces failure "$name" "$code" 160 "${failure%.failed}.error"
    unexpected "$code" "$(cat "$stage/message")"
}

# The archived runtime controls keep the first 240 characters of the
# earlier message, so name the trial in the same form.
memory_compare() {
    proof_reader memory_receipt
    code=0
    "$reader" compare "$memory" "$stage/packet" "$stage/replies" >"$stage/same" 2>"$stage/refusal" || code=$?
    if [ "$code" = 0 ]; then
        [ -s "$stage/same" ] || proof_die 'invalid Core inputs'
        return 0
    fi
    [ "$code" = 1 ] || proof_die "memory_receipt ended with status $code"
    message=$(sed -n 1p "$stage/refusal") || exit 1
    label=$(printf '%s\n' "$message" |
        sed -nE 's/^(combined|policy) (clean state|monitored state|access) trial [0-9]+ record .*$/\2/p')
    if [ -z "$label" ]; then
        [ -z "$failure" ] || memory_failed
        refuse "$(cat "$stage/refusal")"
    fi
    [ "$label" != 'monitored state' ] || refuse 'different architectural observations'
    detail=${message#* trial }
    proof_call "$stage/message" joint_sites refusal "$stage/trials" "${label##* }" "${detail%% *}" "${detail#* }"
    refuse "$(cat "$stage/message")"
}

# memory_blobs DIR cuts the recorded files out of the packet.
memory_blobs() {
    listed '.[0]|to_entries[]|"\(.key) \(.value[0]) \(.value[1])"' "$stage/header" >"$stage/ranges"
    while read -r name first last; do
        absent "$1/$name" || proof_die 'duplicate filename'
        span "$stage/packet" "$first" "$last" >"$1/$name" || exit 1
    done <"$stage/ranges" || exit 1
}
