#!/bin/sh
# Compare reset-to-conversion and AdvSIMD programs on both joint Arm builds
# with independently predicted machine states, and check the proofs of the
# conversions. The readers named below own every form, state and comparison.
# This script passes their documents on, runs Clang, the linked observers
# and Lean and compares the archive.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_float_trials.sh --packet DIR --arm DIR [BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-vectors --packet DIR --arm DIR'
    echo '                                  [--vector DIR [--bits DIR] | BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-fixed --packet DIR --arm DIR --concrete DIR [BUILDS] OUTPUT'
    echo '       integrated_float_trials.sh --run-decoder --packet DIR --arm DIR --effects DIR [--gmp DIR] OUTPUT'
    echo 'BUILDS is --build DIR --policy-build DIR --gmp DIR, which --out requires.'
    echo 'OUTPUT is --archive DIR, or --out DIR --lean-bin DIR.'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
stage=$work/stage
data=$work/data
mkdir "$stage"
plan=$here/trial_traces/plan.json
decoder=$here/conversion_decoder/profile.json
vectors=$here/vector_replay/profile.json
fixed=$here/fixed_closure/profile.json

source_file() {
    printf '%s/arm/%03d' "$stage" "$(jq --arg name "$1" 'index($name)+1' "$stage/names.json")"
}
file_digest() { printf '"%s"\n' "$(sha "$1")"; }
pin_text() { proof_value "$1" "/$2"; }

# Recorded producers of the reports, after a check of the present sources.
recorded_oracles() {
    proof_call "$1" simd_trials oracles "$here/simd_trials/oracles.json" \
        "$(CDPATH='' cd -- "$here/../../.." && pwd -P)"
}

# definitions OUTPUT NAMES SPANS MODEL reads the generated functions among
# NAMES. The readers reject a missing one.
definitions() {
    jq -c --slurpfile spans "$3" '[.[]|strings|select(in($spans[0]))]|unique' "$2" >"$1.names"
    proof_call "$1" joint_build bodies "$1.names" "$3" "$4"
    rm "$1.names"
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

# Clauses, misses and routes of the A64 floating-point group in both languages.
float_dispatch() {
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    group=$(pin_text "$decoder" group)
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
    proof_archive compact "$stage/reply" >"$stage/masks"
}

# observer_source MODEL OUTPUT
observer_source() {
    model_layout "$1" "$2.abi"
    proof_call "$2" trial_traces driver "$plan" "$1" "$2.abi" "$here/trial_traces/observer.c.in"
    rm "$2.abi"
}

# Link the observer with both builds. An archive check runs neither.
paired_links() {
    observer_source "$combined" "$data/driver.c"
    observer_source "$policy" "$stage/driver.c"
    cmp -s "$data/driver.c" "$stage/driver.c" || proof_die 'different observer ABI'
    programs=
    [ -n "$opt_out" ] || return 0
    mkdir "$stage/combined"
    ln -s "$stage/joint.c" "$stage/combined/armv9.c"
    ln -s "$stage/lib" "$stage/combined/lib"
    cp "$stage/runtime" "$stage/combined/runtime"
    joint_load combined "$opt_build" "$stage/combined" 'wrong integrated build'
    joint_verify policy "$opt_policy_build" "$stage"
    link_number=0
    for kind in combined policy; do
        folder=$stage
        [ "$kind" = policy ] || folder=$stage/combined
        mkdir "$stage/link.$kind"
        program=$(joint_link "$kind" "$opt_gmp" "$data/driver.c" "$folder" "$stage/link.$kind") || exit 1
        same "$(sha "$program")" "$(proof_value "$plan" "/links/$link_number")" || proof_die 'wrong float link'
        link_number=$((link_number+1))
    done
    programs="$stage/link.combined/trial $stage/link.policy/trial"
}

# run_traces FOLDER runs FOLDER/n.in on both programs, three at a time, and
# compares every state with FOLDER/n.want. The first failure in order counts.
run_traces() {
    (cd "$1" && find . -name '*.in' | sort | xargs -n 8 -P 3 sh -c '
        first=$0
        second=$1
        shift
        for trial do
            trial=${trial%.in}
            for program in "$first" "$second"; do
                status=0
                cat "$trial.in" | (ulimit -t 15; exec "$program") >"$trial.got" 2>"$trial.errors" || status=$?
                if [ "$status" != 0 ] || [ -s "$trial.errors" ]; then
                    echo "$status" >"$trial.failed"
                    break
                fi
                if ! cmp -s "$trial.want" "$trial.got"; then
                    echo state >"$trial.failed"
                    break
                fi
            done
            [ -e "$trial.failed" ] || rm "$trial.got" "$trial.errors"
        done' "$stage/link.combined/trial" "$stage/link.policy/trial") 2>/dev/null || proof_die 'trial scheduling failed'
    failed=$(cd "$1" && find . -name '*.failed' | sort | head -n 1)
    [ -n "$failed" ] || return 0
    failed=$1/${failed%.failed}
    status=$(cat "$failed.failed")
    if [ "$status" = state ]; then
        [ ! -e "$failed.lane" ] || cat "$failed.lane" >&2
        proof_call "$stage/reason" trial_traces difference "$failed.in" "$failed.want" "$failed.got"
    else
        [ "$status" -le 128 ] || status=$((128-status))
        proof_call "$stage/reason" trial_traces failure 'conversion trial exit' "$status" 180 "$failed.errors"
    fi
    cat "$stage/reason" >&2
    exit 1
}

# take_page: split $stage/page, run its programs and append its records.
take_page() {
    proof_split "$stage/page" "$stage/head" "$stage/body"
    IFS='[,]' read -r _ next size _ <"$stage/head"
    if [ -n "$folder" ]; then
        run_traces "$folder"
        rm -rf "$folder"
    fi
    cat "$stage/body" >>"$stage/records"
    count=$((count+size))
    while [ "$((shown+1024))" -le "$count" ]; do
        shown=$((shown+1024))
        echo "$label $shown"
    done
}
# trial_folder sets `folder` to a new directory for a fresh run.
trial_folder() {
    folder=
    [ -n "$programs" ] || return 0
    folder=$(mktemp -d "$stage/trials.XXXXXX")
}
start_records() {
    : >"$stage/records"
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

# The parents that each report names.
builds_json() {
    printf '{"combined":"%s","policy":"%s","objects":["%s","%s"]}\n' "$(joint_pin combined report)" \
        "$(joint_pin policy report)" "$(joint_pin combined object)" "$(joint_pin policy object)" >"$1"
}

scalar_receipt() {
    proof_call "$stage/reply" trial_traces receipt "$plan" "$stage/forms" "$stage/records"
    proof_split "$stage/reply" "$stage/head" "$stage/body"
    split_reply "$stage/head" "$stage/body" "$data/programs.bin" "$data/answers.bin" || proof_die 'invalid trial traces'
    proof_call "$stage/checked" float_trials binary16 "$stage/table" "$data/answers.bin"
    proof_call "$stage/disabled" trial_traces find "$stage/programs" disabled
    mkdir "$stage/control"
    predicted "$(cat "$stage/disabled")" 1 "$stage/control"
    proof_call "$stage/slots" trial_traces controls "$plan" "$stage/control/000001.in" "$stage/control/000001.want"
    recorded_oracles "$stage/oracles"
    proof_value "$stage/head" /4
    echo
    builds_json "$stage/builds"
    json "$stage/report" '{"combined":$1/combined,"policy":$1/policy,"objects":$1/objects,"decoder_body":$2/body,
        "links":$3/links,"counts":$4/1,"legal":$4/2,"binary16_check":$5,"rejected_slots":$6,
        "oracle":$7/integrated_float_reference}' \
        "$stage/builds" "$decoder" "$plan" "$stage/head" "$stage/checked" "$stage/slots" "$stage/oracles"
    json "$stage/tables" '{"forms":$1,"traces":$2/3}' "$stage/forms" "$stage/head"
    spread "$stage/tables" "$data"
    module=$(proof_value "$plan" /module)
    proof_place "$here/$module.lean" "$module.lean"
    seal_report "$(proof_value "$plan" /report)" "$stage/report" "$plan" 1 ''
}

scalars() {
    host_options 'packet arm build policy-build gmp lean-bin out archive' '' 'packet arm' "$@"
    fresh_options
    float_models
    paired_links
    conversion_masks
    jq -c 'map(.[0:3])' "$stage/masks" >"$stage/table"
    proof_call "$stage/forms" float_trials forms "$stage/table"
    scalar_traces
    scalar_receipt
}

fresh_options() {
    [ -n "$opt_lean_bin" ] && lean_given=1 || lean_given=
    [ -n "$opt_out" ] && out_given=1 || out_given=
    [ "$lean_given" = "$out_given" ] || proof_die 'use --lean-bin with --out'
    for given in "$opt_build" "$opt_policy_build" "$opt_lean_bin" "$opt_gmp"; do
        if [ -n "$given" ]; then given=1; fi
        [ "$given" = "$out_given" ] || proof_die 'use --build --policy-build --lean-bin --gmp with --out'
    done
}

# Every selector of the vector group, its handlers and its conversions.
vector_selection() {
    float_dispatch
    generated_dispatch "$spans" "$combined"
    json "$stage/request" '{"source":$1/1,"expected":$1/2,"roots":$1/0,"emitted":$2/0,"miss":$2/1,"routes":$3/0}' \
        "$stage/rows" "$stage/clauses" "$stage/routes"
    jq -c --slurpfile rows "$stage/rows" '. as $sites|([$rows[0][1][].target]|unique) as $names|
        $names+[$names[]|$sites[.]//empty|.target]' "$parent/formals/sites.json" >"$stage/handlers"
    definitions "$stage/bodies" "$stage/handlers" "$spans" "$combined"
    proof_call "$stage/chosen" vector_selectors select "$stage/request" "$parent/formals/sites.json" "$stage/bodies"
    proof_call "$stage/reply" vector_replay select "$vectors" "$stage/chosen"
    proof_split "$stage/reply" "$stage/head" "$stage/opcodes"
    proof_json "$stage/head" /0 >"$stage/bindings"
    proof_json "$stage/head" /1 >"$stage/tags"
    json "$stage/inputs" '$1/2' "$stage/head"
    proof_call "$stage/reply" simd_trials forms "$stage/inputs"
    json "$stage/forms" '$1/0' "$stage/reply"
    proof_json "$stage/reply" /1 >"$stage/rejected"
}

# vector_roles OUTPUT SPANS MODEL binds the conversion loops of one model.
vector_roles() {
    jq -c --slurpfile sites "$stage/bindings" '.converters+[$sites[0][].inner]' "$vectors" >"$1.wanted"
    definitions "$1.bodies" "$1.wanted" "$2" "$3"
    proof_call "$1" vector_selectors bind "$(source_file src/instrs64.sail)" "$1.bodies" "$stage/bindings"
    rm "$1.wanted" "$1.bodies"
}

# The instruction results of this processor, or the recorded ones.
hardware() {
    proof_call "$stage/reply" simd_trials observer "$stage/opcodes" "$here/simd_trials/observer.s.in" \
        "$here/simd_trials/observer.c.in"
    # A zero byte separates the assembly from the C source.
    size=$(LC_ALL=C tr '\n\000' ' \n' <"$stage/reply" | head -n 1 | wc -c)
    head -c "$((size-1))" "$stage/reply" >"$data/cases.s"
    tail -c "+$((size+1))" "$stage/reply" >"$data/hardware.c"
    proof_call "$stage/seeds" simd_trials seeds
    pin=$(pin_text "$vectors" data)
    if [ -n "$opt_archive" ]; then
        take "$opt_archive/hardware.bin" "$data/hardware.bin" 2097152 "$pin"
        return
    fi
    mkdir "$stage/host"
    cp "$data/hardware.c" "$stage/host/native.c"
    cp "$data/cases.s" "$stage/host/cases.s"
    (cd "$stage/host" && /usr/bin/clang -O0 -Wl,-reproducible native.c cases.s -o native) >&2 ||
        proof_die 'hardware observer compilation failed'
    status=0
    feed "$stage/seeds" "$stage/host" 120 ./native >"$data/hardware.bin" 2>"$stage/errors" || status=$?
    if [ "$status" != 0 ] || [ -s "$stage/errors" ]; then
        [ "$status" -le 128 ] || status=$((128-status))
        proof_call "$stage/reason" trial_traces failure 'hardware comparison' "$status" 200 "$stage/errors"
        cat "$stage/reason" >&2
        exit 1
    fi
    same "$(sha "$stage/host/native")" "$(pin_text "$vectors" host)" || proof_die 'wrong hardware observer'
    same "$(sha "$data/hardware.bin")" "$pin" || proof_die 'unexpected hardware result'
}

# Classify each selector and cut the requests of the ordinary groups.
vector_payloads() {
    json "$stage/request" '[$1,$2]' "$stage/forms" "$stage/rejected"
    proof_call "$stage/classes" vector_replay classify "$vectors" "$stage/inputs" "$stage/request"
    proof_call "$stage/predicted" simd_trials answers "$stage/forms"
    proof_call "$stage/groups" vector_extra "$stage/classes" "$stage/seeds" "$data/hardware.bin" "$stage/predicted"
    proof_call "$stage/reply" vector_replay prepare "$vectors" "$stage/classes" "$stage/groups"
    proof_split "$stage/reply" "$stage/head" "$stage/payload.traps"
    json "$stage/selectors" '$1/0' "$stage/head"
    json "$stage/valid" '$1/1' "$stage/head"
    proof_call "$stage/coverage" vector_selectors coverage "$stage/bindings" "$stage/valid" \
        "$(proof_archive count "$stage/tags")"
    cp "$stage/forms" "$stage/payload.forms"
    proof_json "$stage/head" /2 >"$stage/ranges"
    number=0
    jq -r '.[]|"\(.[0]) \(.[1])"' "$stage/ranges" >"$stage/cuts"
    while read -r from to; do
        span "$stage/groups" "$from" "$to" >"$stage/payload.$number"
        number=$((number+1))
    done <"$stage/cuts"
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

vector_receipt() {
    vector_roles "$stage/roles" "$spans" "$combined"
    hardware
    vector_payloads
    printf 'Coverage '
    proof_json "$stage/coverage" /1 >"$stage/covered"
    show "$stage/covered"
    start_records 'Vector programs'
    jq -r '.schedule[]|map(tostring)|join(" ")' "$vectors" >"$stage/schedule"
    while read -r mode key options; do
        # The options are at most one number.
        # shellcheck disable=SC2086
        vector_traces plain "$mode" "$stage/payload.$key" $options
    done <"$stage/schedule"
    recorded_oracles "$stage/oracles"
    builds_json "$stage/builds"
    json "$stage/request" '[{"combined":$1/combined,"policy":$1/policy,"objects":$1/objects,"formals":$2/formals/report,
        "observer":$3/report,"links":$3/links,"coverage":$4},$5]' "$stage/builds" \
        "$here/operand_audit/stages.json" "$plan" "$stage/covered" "$stage/oracles"
    proof_call "$stage/reply" vector_replay receipt "$vectors" "$stage/records" "$stage/request"
    proof_split "$stage/reply" "$stage/facts" "$data/programs.bin"
    json "$stage/report" '$1/0' "$stage/facts"
    printf 'Totals per build '
    proof_json "$stage/facts" /0/total >"$stage/total"
    show "$stage/total"
    json "$stage/tables" '{"targets":$1/0,"bindings":$2,"selectors":$3,"arithmetic":$4,"forms":$5,"traces":$6/1}' \
        "$stage/coverage" "$stage/bindings" "$stage/selectors" "$stage/roles" "$stage/forms" "$stage/facts"
    spread "$stage/tables" "$data"
    module=$(pin_text "$vectors" module)
    proof_place "$here/$module.lean" "$module.lean"
    seal_report "$(pin_text "$vectors" report)" "$stage/report" "$vectors" 1 ''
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

# The Makoto plan owns all pins, source names, templates and controls.
vector_proof() {
    phase=elements
    checker=packed-proof
    if [ -n "$opt_bits" ]; then
        phase=decoders
        checker=decoder-proof
    fi
    proof_call "$stage/plan" vector_elements plan "$phase"
    names=$(jq -r '.modules[]' "$stage/plan")
    set --
    for name in $names; do set -- "$@" "$here/$name.lean"; done
    texts_json "$stage/files" "$@"
    members='"bindings":$1,"tags":$2,"forms":$3,"rejected":$4,"policy":#5,"files":$6'
    set -- "$stage/bindings" "$stage/tags" "$stage/forms" "$stage/rejected" "$policy" "$stage/files"
    for key in $(jq -r '.parents|keys[]' "$stage/plan"); do
        case $key in vector) archive=$opt_vector ;; bits) archive=$opt_bits ;; *) proof_die 'unknown vector parent' ;; esac
        proof_pinned "$key" "$archive" "$(proof_value "$stage/plan" "/parents/$key")"
        names=$(jq -r --arg key "$key" '.read[$key][]' "$stage/plan")
        parent_texts "$stage/parent.$key" "$parent/$key"
        set -- "$@" "$stage/parent.$key"
        members="$members,\"$key\":\$$#"
    done
    policy_spans
    if [ "$(proof_json "$stage/plan" /loops)" = true ]; then
        vector_roles "$stage/roles" "$spans" "$combined"
        vector_roles "$stage/roles.policy" "$stage/policy.spans" "$policy"
        set -- "$@" "$stage/roles" "$stage/roles.policy"
        members="$members,\"roles\":\$$(($#-1)),\"policy_roles\":\$$#"
    fi
    json "$stage/metadata" "{$members}" "$@"
    jq -c --slurpfile sites "$stage/bindings" '.targets as $t|.functions+[$sites[0][]|
        select(.execute as $e|$t|index($e))|.inner]' "$stage/plan" >"$stage/wanted"
    definitions "$stage/first" "$stage/wanted" "$spans" "$combined"
    definitions "$stage/second" "$stage/wanted" "$stage/policy.spans" "$policy"
    set -- "$stage/metadata" "$stage/first" "$stage/second" "$stage/lib/sail.c"
    for name in $(jq -r '.templates[]' "$stage/plan"); do set -- "$@" "$here/vector_elements/$name"; done
    for name in $(jq -r '.sources[]' "$stage/plan"); do set -- "$@" "$(source_file "src/$name")"; done
    proof_call "$stage/result" vector_elements "$checker" "$@"
    proof_json "$stage/result" /files >"$stage/modules.json"
    for name in $(jq -r 'keys[]' "$stage/modules.json"); do
        proof_call "$data/$name.lean" json_packets text "$stage/modules.json" "/$name"
    done
    proof_json "$stage/result" /tables >"$stage/tables"
    spread "$stage/tables" "$data"
    proof_json "$stage/plan" /report >"$stage/report"
    seal_report "$(proof_value "$stage/plan" /pin)" "$stage/report" "$stage/plan" 1 ''
}

# parent_texts OUTPUT DIR with file names in `names`.
parent_texts() {
    parent_output=$1
    parent_folder=$2
    set --
    for name in $names; do set -- "$@" "$parent_folder/$name"; done
    texts_json "$parent_output" "$@"
}

vector_trials() {
    host_options 'packet arm build policy-build gmp lean-bin vector bits out archive' '' 'packet arm' "$@"
    [ -z "$opt_bits" ] || [ -n "$opt_vector" ] || misuse '--bits requires --vector'
    if [ -n "$opt_vector" ]; then
        [ -z "$opt_build$opt_policy_build$opt_gmp" ] || misuse '--vector uses the existing model inputs'
        if { [ -n "$opt_out" ] && [ -z "$opt_lean_bin" ]; } || { [ -z "$opt_out" ] && [ -n "$opt_lean_bin" ]; }; then
            proof_die 'use --lean-bin with --out'
        fi
    else fresh_options
    fi
    float_models
    vector_selection
    if [ -n "$opt_vector" ]; then
        vector_proof
        return
    fi
    paired_links
    vector_receipt
}

# The handlers, forms and decoder sites of FPToFixed in one model.
# fixed_references OUTPUT SPANS MODEL
fixed_references() {
    proof_call "$1.names" fixed_closure names "$fixed" "$stage/parents"
    definitions "$1.bodies" "$1.names" "$2" "$3"
    proof_call "$1" fixed_closure bind "$fixed" "$stage/parents" "$1.bodies"
    rm "$1.names" "$1.bodies"
}

fixed_parents() {
    proof_call "$stage/elements" vector_elements plan elements
    proof_call "$stage/decoders" vector_elements plan decoders
    json "$stage/pins" '{"vector":$1/report,"vector-bits":$2/pin,"vector-decode":$3/pin}' \
        "$vectors" "$stage/elements" "$stage/decoders"
    for key in vector vector-bits vector-decode; do
        proof_pinned "$key" "$opt_concrete/$key" "$(proof_value "$stage/pins" "/$key")"
        names=$(jq -r --arg key "$key" '.parents[$key][]' "$fixed")
        parent_texts "$stage/parent.$key" "$parent/$key"
    done
    names=$(jq -r '.modules[]' "$fixed")
    set --
    for name in $names; do set -- "$@" "$here/$name.lean"; done
    texts_json "$stage/files" "$@"
    json "$stage/parents" '[{"vector":$1,"vector-bits":$2,"vector-decode":$3},$4]' "$stage/parent.vector" \
        "$stage/parent.vector-bits" "$stage/parent.vector-decode" "$stage/files"
}

fixed_trials() {
    host_options 'packet arm build policy-build gmp lean-bin concrete out archive' '' 'packet arm concrete' "$@"
    fresh_options
    float_models
    policy_spans
    paired_links
    fixed_parents
    fixed_references "$stage/callers" "$spans" "$combined"
    proof_call "$stage/wanted" vector_fixed functions
    definitions "$stage/first" "$stage/wanted" "$spans" "$combined"
    definitions "$stage/second" "$stage/wanted" "$stage/policy.spans" "$policy"
    set -- "$stage/first" "$stage/second" "$stage/lib/sail.c"
    for name in $(jq -r '.source[]' "$fixed"); do set -- "$@" "$(source_file "src/$name.sail")"; done
    proof_call "$stage/primitives" vector_fixed bind "$@"
    fixed_references "$stage/changed" "$stage/policy.spans" "$policy"
    cmp -s "$stage/callers" "$stage/changed" || proof_die 'policy changed caller'
    json "$stage/forms" '$1/0' "$stage/callers"
    start_records 'Vector programs'
    for mode in $(jq -r '.schedule[]' "$fixed"); do vector_traces lanes "$mode" "$stage/forms"; done
    proof_call "$stage/reply" fixed_closure traces "$fixed" "$stage/records" "$stage/forms"
    proof_split "$stage/reply" "$stage/facts" "$data/programs.bin"
    proof_json "$stage/facts" /2 >"$stage/totals"
    sites=$(proof_archive count "$stage/callers" /1)
    forms=$(proof_archive count "$stage/forms")
    echo "FPToFixed $sites sites $forms forms per build $(show "$stage/totals")"
    recorded_oracles "$stage/oracles"
    printf '[%s,%s,%s]\n' "$sites" "$forms" "$(proof_archive count "$stage/primitives" /controls)" >"$stage/sizes"
    builds_json "$stage/builds"
    json "$stage/report" '{"models":[$1/combined,$1/policy],"links":$2/links,
        "parents":[$3/vector,$3/vector-bits,$3/vector-decode,$2/report],"totals":$4/2,"counts":$4/0,
        "sites":$5/0,"legal":$5/1,"mutations":$5/2,"oracle":$6/closure_vector_trials}' \
        "$stage/builds" "$plan" "$stage/pins" "$stage/facts" "$stage/sizes" "$stage/oracles"
    json "$stage/tables" '{"primitives":$1,"sites":$2/1,"traces":$3/1}' "$stage/primitives" "$stage/callers" \
        "$stage/facts"
    spread "$stage/tables" "$data"
    for name in $(jq -r '.modules[]' "$fixed"); do proof_place "$here/$name.lean" "$name.lean"; done
    seal_report "$(proof_value "$fixed" /report)" "$stage/report" "$fixed" 1 ''
}

# The decoders, helpers and carriers of the policy model must have the
# routes, digests and constructors that the profile and the parents name.
conversion_bindings() {
    [ "$(pin_text "$decoder" policy) $(pin_text "$decoder" execution) $(pin_text "$decoder" abi)" = \
        "$(joint_pin policy report) $(effect_pin values) $(stage_pin formals/report)" ] ||
        proof_die 'different conversion parents'
    proof_pinned values "$opt_effects/values" "$(effect_pin values)"
    json "$stage/tree" "\$1/$(pin_text "$decoder" target)" "$parent/values/targets.json"
    policy_spans
    generated_dispatch "$stage/policy.spans" "$policy"
    json "$stage/generated" '[$1/0,$2/0,$2/1,$1/1]' "$stage/routes" "$stage/clauses"
    jq -c --slurpfile plan "$decoder" 'map(.[1])+($plan[0].helpers|keys)|map("z"+gsub("z";"zz"))' \
        "$stage/masks" >"$stage/wanted"
    definitions "$stage/bodies" "$stage/wanted" "$stage/policy.spans" "$policy"
    echo '["FPConvOp","FPRounding"]' >"$stage/types"
    proof_call "$stage/reply" execution_abi enums "$stage/types" "$stage/source.sail" "$policy"
    json "$stage/enums" '[$1/FPConvOp,$1/FPRounding]' "$stage/reply"
    conversion "$stage/reply" bindings "$stage/masks" "$stage/source.sail" "$stage/rows" "$stage/generated" \
        "$stage/bodies" "$stage/enums" "$stage/tree"
}

# Compile the model whose execution function records its operands.
conversion_probe() {
    folder=$stage/probe
    mkdir "$folder"
    cp "$stage"/lib/* "$folder/"
    cp "$stage/observer.c" "$folder/armv9.c"
    cp "$here/conversion_decoder/main.c" "$folder/main.c"
    gmp=$(CDPATH='' cd -- "$opt_gmp" && pwd -P)
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json")
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -Dmain=armv9main -w -c armv9.c &&
        /usr/bin/clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -Wl,-reproducible armv9.o main.c $sources \
            -L "$gmp/lib" -lgmp -lz -o trial) >&2 || proof_die 'conversion probe compilation failed'
    take "$folder/trial" "$stage/program" 134217728 "$(pin_text "$decoder" executable)"
    feed "$data/inputs.bin" "$folder" 240 ./trial >"$data/observed.bin" 2>"$stage/errors" ||
        proof_die 'conversion probe failed'
    [ ! -s "$stage/errors" ] || proof_die 'unexpected observer diagnostic'
}

decoders() {
    host_options 'packet arm effects gmp lean-bin out archive' '' 'packet arm effects' "$@"
    float_models 'changed policy source'
    for name in probe.h main.h main.c; do cp "$here/conversion_decoder/$name" "$data/$name"; done
    conversion "$stage/observer.c" instrument "$policy" "$data/probe.h" "$data/main.h"
    same "$(sha "$stage/observer.c")" "$(pin_text "$decoder" probe)" || proof_die 'wrong observer model'
    conversion_masks
    conversion_bindings
    conversion "$data/inputs.bin" requests "$stage/masks"
    if [ -n "$opt_out" ]; then
        if [ -z "$opt_gmp" ] || [ -z "$opt_lean_bin" ]; then proof_die 'provide --gmp and --lean-bin'; fi
        conversion_probe
    else take "$opt_archive/observed.bin" "$data/observed.bin" 65536
    fi
    conversion "$stage/reply" observations "$stage/masks" "$data/observed.bin" \
        "$here/conversion_decoder/FloatRows.lean.in"
    proof_split "$stage/reply" "$stage/head" "$data/FloatRows.lean"
    json "$stage/report" '$1/1' "$stage/head"
    proof_json "$stage/head" /1/coverage >"$stage/coverage"
    echo "$(show "$stage/coverage") $(proof_archive count "$stage/head" /0) reached static calls"
    json "$stage/tables" '{"masks":$1,"reached":$2/0}' "$stage/masks" "$stage/head"
    spread "$stage/tables" "$data"
    proof_place "$here/IntegratedFloat.lean" IntegratedFloat.lean
    jq -c '{imports,negative:.controls}' "$decoder" >"$stage/plan"
    seal_report "$(pin_text "$decoder" report)" "$stage/report" "$stage/plan" 1 ''
}

case ${1:-} in
    --run-vectors) shift; vector_trials "$@" ;;
    --run-fixed) shift; fixed_trials "$@" ;;
    --run-decoder) shift; decoders "$@" ;;
    *) scalars "$@" ;;
esac
finished=yes
