# shellcheck shell=sh
# The programs that reset both joint builds, set a state and run a
# floating-point or AdvSIMD instruction. integrated_float_trials.sh and
# runtime_replay.sh use them. Source this file after effect_host.sh. It
# defines the functions below and the paths of the four plans. Each function
# stops the (sub)shell at a failed step.
#
#   float_plans              the pinned plan of the decoder. Call this first.
#   float_models [REASON]    both models and their definition indexes
#   observer_source MODEL OUTPUT
#                            the C observer for one model
#   paired_links             link it with both builds
#   float_forms              the scalar conversions and their legal forms
#   collect_floats           every scalar program with its answers
#   vector_selection         selectors, handlers and conversions
#   vector_roles OUTPUT SPANS MODEL
#                            the conversion loops of one model
#   compare_host             classes and requests of the vector programs
#   collect_vectors          every vector program and the report
#   fixed_parents            the parents of the FPToFixed proof
#   fixed_references OUTPUT SPANS MODEL
#                            [forms, sites] of FPToFixed in one model
#   collect_fixed            every FPToFixed program
#   conversion_masks, float_dispatch, generated_dispatch, definitions,
#   policy_spans, builds_json, recorded_oracles, texts_json, parent_texts
#
# The caller sets
#   stage        an empty directory
#   data         the directory of the new archive. It receives driver.c,
#                programs.bin and answers.bin. compare_host reads
#                hardware.bin from it.
#   opt_packet, opt_arm      the pinned sources
#   opt_concrete             the parents of fixed_parents
#   opt_out      not empty for paired_links to link the programs with the
#                builds opt_build and opt_policy_build and GMP in opt_gmp
# paired_links sets `first_program` and `second_program`. The collectors run
# each program on both, or only predict the answers when they are empty. A
# caller may set them to its own pair and repeat a collector. float_models
# sets `combined`, `spans` and `policy`.

plan=$here/trial_traces/plan.json
decoder=$here/conversion_decoder/profile.json
vectors=$here/vector_replay/profile.json
fixed=$here/fixed_closure/profile.json

pin_text() { proof_value "$1" "/$2"; }

float_plans() {
    take "$decoder" "$work/plan" 16384 13a666624cc2f60e8ffef143419ef475e9b0a80a46c4b3cad426393ed405cc77
    rm "$work/plan" || exit 1
}

# Recorded producers of the reports, after a check of the present sources.
recorded_oracles() {
    proof_call "$1" simd_trials oracles "$here/simd_trials/oracles.json" \
        "$(CDPATH='' cd -- "$here/../../.." && pwd -P)"
}

# definitions OUTPUT NAMES SPANS MODEL reads the generated functions among
# NAMES. The readers reject a missing one.
definitions() {
    jq -c --slurpfile spans "$3" '[.[]|strings|select(in($spans[0]))]|unique' "$2" >"$1.names" || exit 1
    proof_call "$1" joint_build bodies "$1.names" "$3" "$4"
    rm "$1.names" || exit 1
}

# Both models: $combined and $policy with their definition indexes.
float_models() {
    joint_refusal=${1:-different constrained selection}
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    combined=$stage/joint.c
    spans=$stage/joint.spans
    policy=$stage/armv9.c
}

policy_spans() { [ -s "$stage/policy.spans" ] || proof_call "$stage/policy.spans" compiler_views index "$policy"; }

# float_dispatch and generated_dispatch read the clauses, misses and routes
# of the A64 floating-point group in the two languages.
float_dispatch() {
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    group=$(pin_text "$decoder" group) || exit 1
    decoder_clauses "$stage"
    json "$stage/rows" "[\$1/2/A64,\$1/0/$group,\$1/1/$group]" "$stage/dispatch"
}

# generated_dispatch SPANS MODEL
generated_dispatch() {
    decoder_unit "$stage/routes" A64 "$1" "$2"
    decoder_unit "$stage/clauses" "$group" "$1" "$2"
}

conversion() {
    conversion_output=$1
    conversion_mode=$2
    shift 2
    proof_call "$conversion_output" conversion_decoder "$conversion_mode" "$decoder" "$@"
}

# The checked conversion clauses as [tag, name, mask, fields] in $stage/masks.
conversion_masks() {
    float_dispatch
    conversion "$stage/reply" clauses "$parent/formals/sites.json" "$(source_file src/instrs64.sail)" \
        "$stage/source.sail" "$here/conversion_decoder/Clause.sail.in" "$stage/rows"
    archive_answer compact "$stage/reply" >"$stage/masks" || exit 1
}

# float_forms reads the checked conversions and lists their legal forms.
float_forms() {
    conversion_masks
    jq -c 'map(.[0:3])' "$stage/masks" >"$stage/table" || exit 1
    proof_call "$stage/forms" float_trials forms "$stage/table"
}

# observer_source MODEL OUTPUT
observer_source() {
    model_layout "$1" "$2.abi"
    proof_call "$2" trial_traces driver "$plan" "$1" "$2.abi" "$here/trial_traces/observer.c.in"
    rm "$2.abi" || exit 1
}

# Link the observer with both builds. An archive check runs neither.
paired_links() {
    observer_source "$combined" "$data/driver.c"
    observer_source "$policy" "$stage/driver.c"
    cmp -s "$data/driver.c" "$stage/driver.c" || proof_die 'different observer ABI'
    first_program=
    second_program=
    [ -n "$opt_out" ] || return 0
    mkdir "$stage/combined" || exit 1
    ln -s "$stage/joint.c" "$stage/combined/armv9.c" || exit 1
    ln -s "$stage/lib" "$stage/combined/lib" || exit 1
    cp "$stage/runtime" "$stage/combined/runtime" || exit 1
    joint_load combined "$opt_build" "$stage/combined" 'wrong integrated build'
    joint_verify policy "$opt_policy_build" "$stage"
    link_number=0
    for kind in combined policy; do
        folder=$stage
        [ "$kind" = policy ] || folder=$stage/combined
        mkdir "$stage/link.$kind" || exit 1
        program=$(joint_link "$kind" "$opt_gmp" "$data/driver.c" "$folder" "$stage/link.$kind") || exit 1
        same "$(sha "$program")" "$(proof_value "$plan" "/links/$link_number")" || proof_die 'wrong float link'
        link_number=$((link_number+1))
    done
    first_program=$stage/link.combined/trial
    second_program=$stage/link.policy/trial
}

# run_traces FOLDER runs FOLDER/n.in on $first_program and then on
# $second_program, three trials at a time, and compares every state with
# FOLDER/n.want. The first failure in order counts. A wrong state or an
# error status of a program ends with $refusal_status if a caller sets it.
run_traces() {
    (cd "$1" && find . -name '*.in' >names && sort names >order && xargs -n 8 -P 3 sh -c '
        first=$0
        second=$1
        shift
        for trial do
            trial=${trial%.in}
            for program in "$first" "$second"; do
                status=0
                cat "$trial.in" | (ulimit -t 15; exec "$program") >"$trial.got" 2>"$trial.errors" || status=$?
                if [ "$status" != 0 ] || [ -s "$trial.errors" ]; then
                    echo "$status" >"$trial.failed" || exit 255
                    break
                fi
                if ! cmp -s "$trial.want" "$trial.got"; then
                    echo state >"$trial.failed" || exit 255
                    break
                fi
            done
            [ -e "$trial.failed" ] || rm "$trial.got" "$trial.errors"
        done' "$first_program" "$second_program" <order) 2>/dev/null || proof_die 'trial scheduling failed'
    (cd "$1" && find . -name '*.failed' >names && sort names >order) || exit 1
    failed=$(head -n 1 "$1/order") || exit 1
    [ -n "$failed" ] || return 0
    failed=$1/${failed%.failed}
    status=$(cat "$failed.failed") || exit 1
    if [ "$status" = state ]; then
        [ ! -e "$failed.lane" ] || cat "$failed.lane" >&2
        proof_call "$stage/reason" trial_traces difference "$failed.in" "$failed.want" "$failed.got"
    else
        [ "$status" -le 128 ] || status=$((128-status))
        proof_call "$stage/reason" trial_traces failure 'conversion trial exit' "$status" 180 "$failed.errors"
    fi
    unexpected "$status" "$(cat "$stage/reason")"
}

# take_page: split $stage/page, run its programs and append its records.
take_page() {
    parts "$stage/page" "$stage/head" "$stage/body"
    IFS='[,]' read -r _ next size _ <"$stage/head" || exit 1
    if [ -n "$folder" ]; then
        run_traces "$folder"
        rm -rf "$folder" || exit 1
    fi
    cat "$stage/body" >>"$stage/records" || exit 1
    count=$((count+size))
    while [ "$((shown+1024))" -le "$count" ]; do
        shown=$((shown+1024))
        echo "$label $shown"
    done
}

# trial_folder sets `folder` to a new directory for a fresh run.
trial_folder() {
    folder=
    [ -n "$first_program" ] || return 0
    folder=$(mktemp -d "$stage/trials.XXXXXX") || exit 1
}

start_records() {
    : >"$stage/records" || exit 1
    count=0
    shown=0
    label=$1
}

# predicted CURSOR COUNT [FOLDER] leaves the records in $stage/page.
predicted() {
    proof_call "$stage/commands" trial_traces request "$stage/programs" "$1" "$2"
    proof_call "$stage/reply" float_trials predict "$stage/table" "$stage/commands"
    if [ -n "${3:-}" ]; then
        proof_call "$stage/page" trial_traces scalar "$stage/programs" "$1" "$2" "$stage/reply" "$3"
    else proof_call "$stage/page" trial_traces scalar "$stage/programs" "$1" "$2" "$stage/reply"
    fi
}

scalar_traces() {
    proof_call "$stage/programs" float_trials programs "$stage/table"
    start_records 'FP programs'
    cursor=0
    while :; do
        trial_folder
        predicted "$cursor" 64 "$folder"
        take_page
        [ "$next" != 0 ] || break
        cursor=$next
    done
}

# collect_floats runs or predicts every scalar program. The header of the
# receipt is in $stage/head, the programs and answers are in $data.
collect_floats() {
    scalar_traces
    proof_call "$stage/reply" trial_traces receipt "$plan" "$stage/forms" "$stage/records"
    parts "$stage/reply" "$stage/head" "$stage/body"
    split_reply "$stage/head" "$stage/body" "$data/programs.bin" "$data/answers.bin" || proof_die 'invalid trial traces'
}

# builds_json OUTPUT: the parents that each report names.
builds_json() {
    set -- "$1" "$(joint_pin combined report)" "$(joint_pin policy report)" "$(joint_pin combined object)" \
        "$(joint_pin policy object)"
    for name do [ -n "$name" ] || exit 1; done
    printf '{"combined":"%s","policy":"%s","objects":["%s","%s"]}\n' "$2" "$3" "$4" "$5" >"$1" || exit 1
}

# Every selector of the vector group, its handlers and its conversions.
vector_selection() {
    float_dispatch
    generated_dispatch "$spans" "$combined"
    json "$stage/request" '{"source":$1/1,"expected":$1/2,"roots":$1/0,"emitted":$2/0,"miss":$2/1,"routes":$3/0}' \
        "$stage/rows" "$stage/clauses" "$stage/routes"
    jq -c --slurpfile rows "$stage/rows" '. as $sites|([$rows[0][1][].target]|unique) as $names|
        $names+[$names[]|$sites[.]//empty|.target]' "$parent/formals/sites.json" >"$stage/handlers" || exit 1
    definitions "$stage/bodies" "$stage/handlers" "$spans" "$combined"
    proof_call "$stage/chosen" vector_selectors select "$stage/request" "$parent/formals/sites.json" "$stage/bodies"
    proof_call "$stage/reply" vector_replay select "$vectors" "$stage/chosen"
    parts "$stage/reply" "$stage/head" "$stage/opcodes"
    proof_json "$stage/head" /0 >"$stage/bindings" || exit 1
    proof_json "$stage/head" /1 >"$stage/tags" || exit 1
    json "$stage/inputs" '$1/2' "$stage/head"
    proof_call "$stage/reply" simd_trials forms "$stage/inputs"
    json "$stage/forms" '$1/0' "$stage/reply"
    proof_json "$stage/reply" /1 >"$stage/rejected" || exit 1
}

# vector_roles OUTPUT SPANS MODEL binds the conversion loops of one model.
vector_roles() {
    jq -c --slurpfile sites "$stage/bindings" '.converters+[$sites[0][].inner]' "$vectors" >"$1.wanted" || exit 1
    definitions "$1.bodies" "$1.wanted" "$2" "$3"
    proof_call "$1" vector_selectors bind "$(source_file src/instrs64.sail)" "$1.bodies" "$stage/bindings"
    rm "$1.wanted" "$1.bodies" || exit 1
}

# compare_host classifies each selector with $data/hardware.bin, the results
# of the processor, and cuts the requests of the ordinary groups.
compare_host() {
    same "$(sha "$data/hardware.bin")" "$(pin_text "$vectors" data)" || proof_die 'unexpected hardware result'
    [ -s "$stage/seeds" ] || proof_call "$stage/seeds" simd_trials seeds
    json "$stage/request" '[$1,$2]' "$stage/forms" "$stage/rejected"
    proof_call "$stage/classes" vector_replay classify "$vectors" "$stage/inputs" "$stage/request"
    proof_call "$stage/predicted" simd_trials answers "$stage/forms"
    proof_call "$stage/groups" vector_extra "$stage/classes" "$stage/seeds" "$data/hardware.bin" "$stage/predicted"
    proof_call "$stage/reply" vector_replay prepare "$vectors" "$stage/classes" "$stage/groups"
    parts "$stage/reply" "$stage/head" "$stage/payload.traps"
    json "$stage/selectors" '$1/0' "$stage/head"
    json "$stage/valid" '$1/1' "$stage/head"
    tags=$(archive_answer count "$stage/tags") || exit 1
    proof_call "$stage/coverage" vector_selectors coverage "$stage/bindings" "$stage/valid" "$tags"
    proof_json "$stage/coverage" /1 >"$stage/covered" || exit 1
    cp "$stage/forms" "$stage/payload.forms" || exit 1
    proof_json "$stage/head" /2 >"$stage/ranges" || exit 1
    number=0
    listed '.[]|"\(.[0]) \(.[1])"' "$stage/ranges" >"$stage/cuts"
    while read -r from to; do
        span "$stage/groups" "$from" "$to" >"$stage/payload.$number" || exit 1
        number=$((number+1))
    done <"$stage/cuts" || exit 1
}

# vector_traces plain|lanes MODE INPUT [OPTION...] reads bounded pages.
vector_traces() {
    trace_form=$1
    trace_mode=$2
    trace_input=$3
    shift 3
    cursor=0
    while :; do
        proof_call "$stage/trials" simd_trials "$trace_mode" "$trace_input" "$cursor" "$@"
        trial_folder
        if [ -n "$folder" ]; then
            proof_call "$stage/page" trial_traces vector "$vectors" "$stage/trials" "$trace_form" "$folder"
        else proof_call "$stage/page" trial_traces vector "$vectors" "$stage/trials" "$trace_form"
        fi
        take_page
        [ "$next" != 0 ] || break
        [ "$next" -gt "$cursor" ] || proof_die 'vector trial cursor stalled'
        cursor=$next
    done
}

# collect_vectors runs or predicts the vector schedule after compare_host.
# $stage/facts holds the report and the trace index.
collect_vectors() {
    start_records 'Vector programs'
    listed '.schedule[]|map(tostring)|join(" ")' "$vectors" >"$stage/schedule"
    while read -r mode key options; do
        # The options are at most one number.
        # shellcheck disable=SC2086
        vector_traces plain "$mode" "$stage/payload.$key" $options
    done <"$stage/schedule" || exit 1
    recorded_oracles "$stage/oracles"
    builds_json "$stage/builds"
    json "$stage/request" '[{"combined":$1/combined,"policy":$1/policy,"objects":$1/objects,"formals":$2/formals/report,
        "observer":$3/report,"links":$3/links,"coverage":$4},$5]' "$stage/builds" \
        "$here/operand_audit/stages.json" "$plan" "$stage/covered" "$stage/oracles"
    proof_call "$stage/reply" vector_replay receipt "$vectors" "$stage/records" "$stage/request"
    parts "$stage/reply" "$stage/facts" "$data/programs.bin"
}

# texts_json OUTPUT FILE... with names in `names` makes an object of texts.
texts_json() {
    texts_output=$1
    shift
    texts_n=0
    texts_list=
    for name in $names; do
        texts_n=$((texts_n+1))
        texts_list="$texts_list,\"$name\":%$texts_n"
    done
    json "$texts_output" "{${texts_list#,}}" "$@"
}

# parent_texts OUTPUT DIR with file names in `names`.
parent_texts() {
    parent_output=$1
    parent_folder=$2
    set --
    for name in $names; do set -- "$@" "$parent_folder/$name"; done
    texts_json "$parent_output" "$@"
}

# fixed_parents puts the parent proofs and the modules of the FPToFixed
# proof into $stage/parents.
fixed_parents() {
    proof_call "$stage/elements" vector_elements plan elements
    proof_call "$stage/decoders" vector_elements plan decoders
    json "$stage/pins" '{"vector":$1/report,"vector-bits":$2/pin,"vector-decode":$3/pin}' \
        "$vectors" "$stage/elements" "$stage/decoders"
    for key in vector vector-bits vector-decode; do
        proof_pinned "$key" "$opt_concrete/$key" "$(proof_value "$stage/pins" "/$key")"
        names=$(listed --arg key "$key" '.parents[$key][]' "$fixed") || exit 1
        parent_texts "$stage/parent.$key" "$parent/$key"
    done
    names=$(listed '.modules[]' "$fixed") || exit 1
    set --
    for name in $names; do set -- "$@" "$here/$name.lean"; done
    texts_json "$stage/files" "$@"
    json "$stage/parents" '[{"vector":$1,"vector-bits":$2,"vector-decode":$3},$4]' "$stage/parent.vector" \
        "$stage/parent.vector-bits" "$stage/parent.vector-decode" "$stage/files"
}

# The handlers, forms and decoder sites of FPToFixed in one model.
# fixed_references OUTPUT SPANS MODEL
fixed_references() {
    proof_call "$1.names" fixed_closure names "$fixed" "$stage/parents"
    definitions "$1.bodies" "$1.names" "$2" "$3"
    proof_call "$1" fixed_closure bind "$fixed" "$stage/parents" "$1.bodies"
    rm "$1.names" "$1.bodies" || exit 1
}

# collect_fixed runs or predicts the trials of FPToFixed for $stage/forms.
# $stage/facts is [counts, trace index, totals].
collect_fixed() {
    start_records 'Vector programs'
    modes=$(listed '.schedule[]' "$fixed") || exit 1
    for mode in $modes; do vector_traces lanes "$mode" "$stage/forms"; done
    proof_call "$stage/reply" fixed_closure traces "$fixed" "$stage/records" "$stage/forms"
    parts "$stage/reply" "$stage/facts" "$data/programs.bin"
}
