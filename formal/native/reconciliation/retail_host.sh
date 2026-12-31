# One native run of the retail call and its comparison with the reference
# recording. Source this file after proof_host.sh, branch_host.sh,
# model_probe.sh and segment_host.sh, with `sdk` set to the Unicorn folder.
# The run ends before its files are read. The reference never steers it.
# This file only defines functions. A failed step leaves the shell with
# status 1, also when the caller runs the function in a condition.
retail_reference=def1dc60e92ac77e6f5ddc23687cd6d5e4e20e8e9d28f689477fe593ea584d50

# Take readers that were built beforehand. segment_host.sh builds the rest.
retail_ready() {
    if [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/$1" ]; then echo "$PROOF_READERS/$1"; fi
}
retail_tools() {
    PATH_CONTROLS=${PATH_CONTROLS:-$(retail_ready path_controls)}
    SEGMENT_FILES=${SEGMENT_FILES:-$(retail_ready segment_files)}
    SEGMENT_TRIAL=${SEGMENT_TRIAL:-$(retail_ready segment_trial)}
    SEGMENT_REPLAY=${SEGMENT_REPLAY:-$(retail_ready segment_replay)}
    MEMORY_FOOTPRINT=${MEMORY_FOOTPRINT:-$(retail_ready memory_footprint)}
    SAIL_PACKETS=${SAIL_PACKETS:-$(retail_ready sail_packets)}
    VECTOR_TRIALS=${VECTOR_TRIALS:-$(retail_ready vector_trials)}
    SAIL_TRIALS=${SAIL_TRIALS:-$(retail_ready sail_trials)}
    MACHO_IMAGE=${MACHO_IMAGE:-$(retail_ready image)}
    TIMED_CLOSURE=${TIMED_CLOSURE:-$(retail_ready timed_closure)}
    VECTOR_CHECKS=${VECTOR_CHECKS:-$(retail_ready vector_checks)}
    RETAIL_LINK=${RETAIL_LINK:-$(retail_ready retail_link)}
    RETAIL_SCHEDULE=${RETAIL_SCHEDULE:-$(retail_ready retail_schedule)}
    segment_tools || exit 1
}

# retail_trial EVIDENCE predicts the trace, runs the call in Unicorn and
# checks the native reference against both.
retail_trial() {
    machine=$1/niuepay-machine
    original=$machine/continuous
    retail_tools
    segment_propose "$1" "$work/trial" || exit 1
    probe_pinned "$work/checked" "$original/checked.json" 1048576 "$retail_reference"
    segment_continuous "$work/trial" "$original/run" 0 "$work/again" || exit 1
    proof_call "$work/prior" run_records reference "$work/checked" "$work/again"
}

# retail_hashes continuous|segmented OUTPUT lists the observer sources.
retail_hashes() {
    mkdir "$work/$1" || exit 1
    proof_reader sail_snapshot
    "$reader" "$1" "$here" "$work/$1" || proof_die 'changed observation site'
    probe_digests "$work/$1" "$2"
}

# retail_versions snapshot|regenerated OUTPUT names the inputs of a run.
retail_versions() {
    model=d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa
    [ "$1" = snapshot ] || model=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
    for name in regenerated_run.h step_stream.h vector_sail.c vector_continuous.h vector_trace.h; do
        pin=$(proof_archive digest "$here/$name") || exit 1
        echo "$pin $name"
    done >"$work/tmp/digests" || exit 1
    jq -acRnS --arg profile "$1" --arg model "$model" \
        --slurpfile runtime "$here/regenerated_branches/runtime.json" '
        {profile: $profile, model_sha256: $model, runtime_sources: $runtime[0][$profile],
         observation_sources: ([inputs | split(" ") | {(.[1]): .[0]}] | add)}' "$work/tmp/digests" >"$2" || exit 1
}

# retail_cases MODE lists the segments of a run in $work/cases.
retail_cases() { proof_call "$work/cases" regenerated_branches cases "$1"; }

retail_boot() {
    if [ ! -s "$work/boot" ]; then segment_boot "$work/trial" "$work/boot" || exit 1; fi
}

# retail_simulate PROGRAM RUN INDEX gives one process one request.
retail_simulate() (
    segment_request "$3" "$work/trial" "$work/request$3" || exit 1
    mkdir "$2/$3" || exit 1
    cd "$2/$3" || exit 1
    "$1" <"$work/request$3" >out || exit 1
    rm "$work/request$3" "$work/request$3".* || exit 1
    echo "Completed run $3"
)

# retail_execute PROGRAM NEW-DIR MODE JOBS runs the built model.
retail_execute() {
    if [ "$3" = continuous ]; then
        retail_boot
        mkdir -- "$2" || exit 1
        i=0
        while [ "$i" -lt 33 ]; do
            mkdir "$2/$i" || exit 1
            i=$((i+1))
        done
        (cd "$2" && "$1" <"$work/boot" >control.bin 2>steps.log) || proof_die 'the continuous run failed'
        return
    fi
    mkdir -- "$2" || exit 1
    retail_cases "$3"
    jq -r '.[]' "$work/cases" >"$work/tmp/indices" || exit 1
    # Start with the longest segment.
    while read -r i; do
        line=$(sed -n "$((i+1))p" "$work/trial/parts") || exit 1
        echo "${line#* } $i"
    done <"$work/tmp/indices" >"$work/tmp/lengths" || exit 1
    sort -s -k1,1nr "$work/tmp/lengths" >"$work/tmp/order" || exit 1
    indices=$(cut -d' ' -f2 "$work/tmp/order") || exit 1
    # The indices are decimal numbers.
    # shellcheck disable=SC2086
    set -- "$1" "$2" "$4" $indices
    program=$1 run=$2 jobs=$3
    shift 3
    while [ "$#" -gt 0 ]; do
        running='' count=0
        while [ "$#" -gt 0 ] && [ "$count" -lt "$jobs" ]; do
            retail_simulate "$program" "$run" "$1" &
            running="$running $!" count=$((count+1))
            shift
        done
        status=0
        for pid in $running; do wait "$pid" || status=1; done
        [ "$status" = 0 ] || proof_die 'a native segment failed'
    done
}

# retail_samples OUTPUT INDICES computes the branch states of both models
# from the image and the predicted offsets of the listed segments.
retail_samples() {
    jq -c --slurpfile indices "$2" '. as $plan | [$indices[0][] | $plan.segments[.].stop - $plan.base]' \
        "$work/trial/plan" >"$work/tmp/offsets" || exit 1
    "$records" words "$work/tmp/offsets" >"$work/tmp/stops" || proof_die 'wrong schedule'
    [ -d "$work/pcs" ] || mkdir "$work/pcs" || exit 1
    jq -r '.[]' "$2" >"$work/tmp/listed" || exit 1
    set -- "$1"
    instructions=0
    while read -r i; do
        if [ ! -f "$work/pcs/$i" ]; then
            line=$(sed -n "$((i+1))p" "$work/trial/parts") || exit 1
            segment_slice "$work/trial/pcs" "${line% *}" "${line#* }" >"$work/pcs/$i" || exit 1
        fi
        instructions=$((instructions + $(wc -c <"$work/pcs/$i") / 4))
        set -- "$@" "$work/pcs/$i"
    done <"$work/tmp/listed" || exit 1
    states=$1
    shift
    proof_call "$states" regenerated_branches samples "$work/trial/trial/image" "$work/tmp/stops" "$@"
    # A JSON line, then one boot state and one state per instruction for each model.
    line=$(head -n 1 "$states" | wc -c) || exit 1
    [ $(($(wc -c <"$states") - line)) = $((2 * (instructions + 1))) ] || proof_die 'wrong branch sample count'
}

# retail_observed ROOT PROFILE INDICES checks one process of a run.
retail_observed() {
    retail_samples "$work/states" "$3"
    first=$(jq '.[0]' "$3") || exit 1
    if [ ! -s "$work/requests/$first" ]; then
        [ -d "$work/requests" ] || mkdir "$work/requests" || exit 1
        segment_request "$first" "$work/trial" "$work/tmp/request" || exit 1
        # The initial registers are in the first 816 bytes.
        head -c 816 "$work/tmp/request" >"$work/requests/$first" || exit 1
        rm "$work/tmp/request" "$work/tmp/request".* || exit 1
    fi
    proof_call "$work/tmp/observed" run_records observed "$2" "$1" "$work/states" "$work/requests/$first" "$3"
    cat "$work/tmp/observed" >>"$work/observed" || exit 1
}

# retail_segment ROOT KIND INDEX compares one recorded reply with the
# reference and checks it again.
retail_segment() {
    rm -rf "$work/now" "$work/was" || exit 1
    segment_read "$3" "$1" "$work/now" || exit 1
    segment_read "$3" "$original/run" "$work/was" || exit 1
    cmp -s "$work/now/out" "$work/was/out" || proof_die "different state trace in $3"
    cmp -s "$work/now/pc.bin" "$work/was/pc.bin" || proof_die "different PC trace in $3"
    cmp -s "$work/now/memory.bin" "$work/was/memory.bin" || proof_die "different memory trace in $3"
    segment_validate "$3" "$work/trial" "$work/now" "$work/record" || exit 1
    # The check leaves the decoded reply in this file.
    proof_call "$work/tmp/visible" run_records visible "$2" "$3" "$work/prior" "$work/record" "$work/validate/fields"
    cat "$work/tmp/visible" >>"$work/visible" || exit 1
}

# retail_splice ROOT joins the branch bytes of all processes.
retail_splice() {
    probe_pinned "$work/tmp/module" "$here/BranchSegments.lean" 1048576 \
        3d242f8c4c4a35fb6ca42c0a7af5235ff359845e628f7e53bf3c6005bfe221cd
    proof_call "$work/cuts" run_records cuts "$work/tmp/module" "$work/trial/plan" "$work/observations"
    jq -r 'to_entries[] | "\(.key) \(.value.steps + 1) \(.value.branch_sha256)"' "$work/observations" \
        >"$work/tmp/pieces" || exit 1
    : >"$work/joined" || exit 1
    while read -r i size pin; do
        probe_pinned "$work/tmp/piece" "$1/$i/branches.bin" "$size" "$pin"
        cat "$work/tmp/piece" >>"$work/joined" || exit 1
    done <"$work/tmp/pieces" || exit 1
    jq -c 'map(.steps + 1)' "$work/observations" >"$work/tmp/list" || exit 1
    "$records" words "$work/tmp/list" >"$work/tmp/sizes" || proof_die 'wrong schedule'
    proof_call "$work/spliced" regenerated_branches stitch "$work/tmp/sizes" "$work/joined"
    retail_samples "$work/states" "$work/cases"
    proof_call "$work/tmp/report" run_records splice "$here/run_records/profile.json" "$work/stats" \
        "$work/tmp/module" "$work/trial/plan" "$work/cuts" "$work/spliced" "$work/states"
    mv "$work/tmp/report" "$work/stats" || exit 1
}

# retail_verify ROOT MODE PROFILE VERSIONS OUTPUT compares one run with the
# reference. ROOT holds the files that the emulator wrote.
retail_verify() {
    proof_reader run_records
    records=$reader
    retail_cases "$2"
    kind=segments
    if [ "$2" = continuous ]; then
        kind=continuous
        retail_boot
        jq -r .request_sha256 "$work/prior" >"$work/tmp/boot" || exit 1
        [ "$(proof_archive digest "$work/boot")" = "$(cat "$work/tmp/boot")" ] || proof_die 'different boot data'
        "$SAIL_PACKETS" boot-data "$work/boot.layout" "$work/boot.memory" >"$work/tmp/pair" || exit 1
        tail -c +1025 "$work/tmp/pair" >"$work/opening" || exit 1
        rm "$work/tmp/pair" || exit 1
        "$PATH_CONTROLS" file "$1/opening.bin" "$(($(wc -c <"$work/opening")))" >"$work/tmp/opening" 2>/dev/null ||
            proof_die 'bad boot'
        cmp -s "$work/tmp/opening" "$work/opening" || proof_die 'different opening state'
        "$PATH_CONTROLS" file "$1/steps.log" 4096 >"$work/tmp/steps" 2>/dev/null || proof_die 'invalid stops'
        "$SEGMENT_FILES" stops "$work/trial/plan" >"$work/tmp/plan" || exit 1
        "$SAIL_PACKETS" stops "$work/tmp/plan" "$work/tmp/steps" >"$work/tmp/reply" || exit 1
    fi
    : >"$work/visible" || exit 1
    : >"$work/observed" || exit 1
    jq -r '.[]' "$work/cases" >"$work/tmp/numbers" || exit 1
    indices=$(cat "$work/tmp/numbers") || exit 1
    for i in $indices; do retail_segment "$1" "$kind" "$i"; done
    if [ "$kind" = continuous ]; then retail_observed "$1" "$3" "$work/cases"
    else
        for i in $indices; do
            echo "[$i]" >"$work/single" || exit 1
            retail_observed "$1/$i" "$3" "$work/single"
        done
    fi
    jq -acsS . "$work/visible" >"$work/rows" || exit 1
    jq -acsS . "$work/observed" >"$work/observations" || exit 1
    jq -c '[.segments[].steps]' "$work/trial/plan" >"$work/counts" || exit 1
    proof_call "$work/packets" run_records packets "$here/run_records/profile.json" "$work/counts" \
        "$machine/retail-steps" "$1" "$work/cases" "$kind"
    proof_call "$work/stats" run_records report "$3" "$2" "$here/run_records/profile.json" "$4" \
        "$work/checked" "$work/rows" "$work/packets" "$work/observations"
    if [ "$3-$2" = regenerated-segments ]; then retail_splice "$1"; fi
    mv "$work/stats" "$5" || exit 1
}

# retail_grouped NUMBER separates the thousands.
retail_grouped() { echo "$1" | sed -e :a -e 's/^\([0-9]*[0-9]\)\([0-9]\{3\}\)/\1,\2/;ta'; }
