# shellcheck shell=sh
# The execution suites of both joint builds. integrated_build.sh and
# runtime_replay.sh use them. This file only defines functions. Source it
# after effect_host.sh. Each function stops the (sub)shell at a failed step.
#
#   trial_suites              run or replay every suite of one build
#   NAME_suite                one of them
#   suite, observe_suite, next_suite
#                             the steps that all suites share
#
# The caller sets
#   build       combined or policy
#   stage       the directory in which joint_stage has prepared that build
#   model       its source, $stage/armv9.c
#   opt_effects, opt_inner, opt_arm    the parent archives
#   opt_out     not empty to link and run the drivers. joint_verify must have
#               left armv9.o in $stage, and opt_gmp names GMP.
#   opt_out=''  replays. $stage/saved is then the authenticated report.
# The suites set `results` to the names of the finished suites. For each NAME
# $stage/result.NAME is the reply of the trial reader and $work/suites/NAME
# holds driver, inputs, expected and coverage.

# suite STAGE METADATA TEMPLATES FILE...
# Give one stage to the trial reader. It returns the answers followed by the
# driver. $suite holds inputs, expected, driver and coverage for the run.
suite() {
    trial=$1
    metadata=$2
    templates=$3
    shift 3
    for name in $templates; do set -- "$@" "$here/joint_trials/$name.c.in"; done
    proof_call "$suite/reply" joint_trials "$trial" "$metadata" "$@"
    parts "$suite/reply" "$suite/framing" "$suite/body"
    size=$(proof_json "$suite/framing" /1) || exit 1
    whole=$(wc -c <"$suite/body") || exit 1
    if [ "$size" -le 0 ] || [ "$size" -ge "$whole" ]; then proof_die 'trial framing'; fi
    head -c "$size" "$suite/body" >"$suite/expected" || exit 1
    tail -c "+$((size+1))" "$suite/body" >"$suite/driver" || exit 1
    proof_json "$suite/framing" /0 >"$suite/coverage" || exit 1
    [ "$trial" != exception ] || trial=a32
    observe_suite
}

# Run the linked driver on the requests or replay the recorded result.
observe_suite() {
    if [ -n "$opt_out" ]; then
        mkdir "$suite/link" || exit 1
        program=$(joint_link "$build" "$opt_gmp" "$suite/driver" "$stage" "$suite/link") || exit 1
        feed "$suite/inputs" "$suite/link" 240 "$program" >"$suite/stdout" 2>"$suite/stderr" ||
            proof_die 'native trial failed'
        linked=$(sha "$program") || exit 1
        set -- run "$linked" "$suite/driver" "$suite/inputs" "$suite/expected" "$suite/coverage" \
            "$suite/stdout" "$suite/stderr"
        rm "$suite/link/armv9.o" "$program" || exit 1
    else
        linked=$(proof_value "$stage/saved" "/trials/$trial/binary") || exit 1
        set -- replay "$linked" "$suite/driver" "$suite/inputs" \
            "$suite/expected" "$suite/coverage"
    fi
    proof_call "$stage/result.$trial" joint_trials "$@"
    results="$results $trial"
    shown=$(show "$suite/coverage") || exit 1
    echo "$trial $shown"
}

# Each suite has its own folder in the private directory.
next_suite() {
    suite=$work/suites/$1
    mkdir -p "$suite" || exit 1
}

# trial_suites runs or replays every suite of $build in the order of the
# report. The suites regenerate their requests and answers and check the
# archived observations before the joint trial reader compares both drivers.
trial_suites() {
    results=
    [ "$build" = combined ] || policy_suite
    count_suite
    for name in vector predicate remaining; do vector_suite "$name"; done
    search_suite
    a32_suite
    conversion_suite
}

policy_suite() {
    next_suite policy
    for name in Unpredictable Constraint; do
        echo "[\"$name\"]" >"$suite/type" || exit 1
        proof_call "$suite/$name" execution_abi enums "$suite/type" "$stage/source.sail" "$model"
    done
    json "$suite/metadata" '[$1/Unpredictable,$2/Constraint,$3]' "$suite/Unpredictable" "$suite/Constraint" \
        "$stage/rules.json"
    : >"$suite/inputs" || exit 1
    suite policy "$suite/metadata" Policy
}

count_suite() {
    next_suite count
    counts=$here/count_trials
    proof_pinned effects "$opt_inner/effects" "$(stage_pin effects/report)"
    json "$suite/request" '[$1,$2]' "$parent/effects/rows.json" "$parent/effects/calls.json"
    model_layout "$model" "$suite/abi"
    proof_call "$suite/source" count_trials harness "$suite/request" "$model" "$suite/abi" "$counts/ABI.c.in" \
        "$counts/PRE.c.in" "$counts/POST.c.in" "$counts/TRAPS.c.in"
    json "$suite/request" '[$1,$2]' "$parent/effects/rows.json" "$parent/effects/counts.json"
    proof_call "$suite/cases" count_trials cases "$suite/request"
    parts "$suite/cases" "$suite/header" "$suite/body"
    split_reply "$suite/header" "$suite/body" "$suite/inputs" "$suite/answers" || proof_die 'trial split'
    jq -c --slurpfile header "$suite/header" '[map(.source),$header[0][1]]' "$parent/effects/rows.json" >"$suite/request" || exit 1
    proof_call "$suite/groups" count_sites groups "$suite/request"
    proof_call "$suite/traps" count_trials traps "$parent/effects/traps.bin"
    [ "$(cat "$suite/traps")" = 65 ] || proof_die 'unexpected trap count'
    count=$(archive_answer count "$parent/effects/rows.json") || exit 1
    json "$suite/metadata" "[$count,\$1]" "$suite/groups"
    suite count "$suite/metadata" '' "$suite/source" "$suite/answers" "$parent/effects/effects.c" \
        "$parent/effects/traps.bin" "$parent/effects/observed.bin"
}

vector_suite() {
    next_suite "$1"
    vector_plan=$here/effect_vectors/plan.json
    if [ "$1" = vector ]; then vector_report=$(proof_value "$vector_plan" /vector/report) || exit 1
    else vector_report=$(proof_value "$here/vector_tables/stages.json" "/$1/report") || exit 1; fi
    proof_pinned "$1" "$opt_effects/$1" "$vector_report"
    rows=$parent/$1/rows.json
    trial_harness "$1" "$model" "$rows" "$suite/source"
    trial_records "$1" "$rows" "$suite"
    if [ "$1" = vector ]; then
        proof_pinned native "$opt_effects/vector-native" "$(proof_value "$vector_plan" /trials/report)"
        native=$parent/native
        denied=$native/traps.bin
        cp "$suite/labels" "$suite/population" || exit 1
    else
        native=$parent/$1
        denied=$native/denied.bin
        jq -c '[(map(.[0])|unique|length),length]' "$suite/labels" >"$suite/population" || exit 1
    fi
    proof_call "$suite/verified" vector_tables "verify-$1" "$suite/population" "$suite/expected" \
        "$native/observed.bin" "$denied"
    count=$(archive_answer count "$rows") || exit 1
    labels=$(archive_answer count "$suite/labels") || exit 1
    printf '[%s,%s]\n' "$count" "$labels" >"$suite/metadata" || exit 1
    mv "$suite/expected" "$suite/answers" || exit 1
    suite "$1" "$suite/metadata" '' "$suite/source" "$suite/answers" "$native/driver.c" "$denied"
}

search_suite() {
    next_suite search
    search=$here/effect_programs/pnext.json
    proof_pinned search "$opt_effects/search" "$(proof_value "$search" /report)"
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    target=$(proof_value "$search" /target) || exit 1
    proof_json "$parent/formals/signatures.json" "/$target" >"$suite/signature" || exit 1
    proof_call "$suite/row" effect_programs search-driver "$search" "$suite/signature"
    json "$suite/rows" '[$1]' "$suite/row"
    trial_harness search "$model" "$suite/rows" "$suite/source"
    proof_json "$suite/signature" /finite >"$suite/finite" || exit 1
    trial_records search "$suite/finite" "$suite"
    proof_call "$suite/offsets" vector_tables verify-search "$suite/expected" "$parent/search/observed.bin"
    echo '{}' >"$suite/metadata" || exit 1
    suite search "$suite/metadata" '' "$suite/source" "$parent/search/observed.bin" "$parent/search/driver.c"
}

a32_suite() {
    next_suite a32
    a32=$here/a32_trials
    proof_pinned a32 "$opt_effects/a32" "$(proof_value "$here/a32_bindings/bindings.json" /report)"
    model_layout "$model" "$suite/abi"
    proof_call "$suite/source" a32_trials harness "$parent/a32/rows.json" "$model" "$suite/abi" \
        "$a32/Headers.c.in" "$a32/Main.c.in"
    a32_cases clamped "$parent/a32/rows.json" "$suite"
    proof_call "$suite/compared" a32_trials compare "$suite/labels" "$parent/a32/clamped.bin" "$suite/answers"
    [ "$(cat "$suite/compared")" = ok ] || proof_die 'A32 observations'
    set -- "$suite/metadata" '' "$suite/source" "$suite/answers" "$parent/a32/trial.c"
    if [ "$build" = combined ]; then suite a32 "$@"; return; fi
    shift 2
    suite exception "$suite/metadata" 'Trap Denied' "$@" "$suite/labels" "$model"
}

conversion_suite() {
    next_suite lp64
    proof_pinned ranges "$opt_effects/ranges" "$(proof_value "$here/effect_bounds/proof.json" /report)"
    proof_call "$suite/reply" conversion_trials trials "$parent/ranges/patterns.json"
    parts "$suite/reply" "$suite/header" "$suite/body"
    split_reply "$suite/header" "$suite/body" "$suite/inputs" "$suite/answers" || proof_die 'conversion trial framing'
    json "$suite/metadata" '{"inside":$1/2,"outside":$1/3}' "$suite/header"
    suite lp64 "$suite/metadata" '' "$here/conversion_trials/trial.c.in" "$suite/answers"
}
