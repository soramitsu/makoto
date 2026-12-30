#!/bin/sh
# Materialize, compile and verify the combined Armv9.4-A and Sail 0.19 repairs.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_build.sh [--run-policy] --packet DIR --arm DIR [--build DIR]'
    echo '       [--gmp DIR] (--archive DIR | --out DIR)'
    echo '       integrated_build.sh --run-policy --constraints --packet DIR --arm DIR'
    echo '       (--archive DIR | --out DIR --lean-bin DIR)'
    echo '       integrated_build.sh --run-mops --packet DIR --arm DIR --inner DIR --values DIR'
    echo '       (--archive DIR | --out DIR --lean-bin DIR --object FILE --gmp DIR)'
    echo '       integrated_build.sh (--trials | --policy-trials) --packet DIR --arm DIR --effects DIR'
    echo '       --inner DIR (--archive DIR | --out DIR --build DIR --gmp DIR)'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
stage=$work/stage
data=$work/data
mkdir "$stage"

build() {
    build=$1
    shift
    if [ "$build" = policy ]; then
        host_options 'packet arm build gmp lean-bin out archive' constraints 'packet arm' "$@"
        if [ -n "$opt_constraints" ]; then
            [ -z "$opt_gmp$opt_build" ] || proof_die 'do not use --gmp or --build for --constraints'
            constraints
            return
        fi
        [ -z "$opt_lean_bin" ] || proof_die 'use --lean-bin only for --constraints'
    else host_options 'packet arm build gmp out archive' '' 'packet arm' "$@"
    fi
    joint_stage "$build" "$opt_packet" "$opt_arm" "$stage"
    if [ "$build" = policy ]; then policy_manifest
    else
        proof_call "$work/comparison" joint_build compare "$here/choice_trials/choices.json" \
            "$stage/original.spans" "$stage/original.c" "$stage/joint.spans" "$stage/armv9.c"
        cp "$stage/choices.patch" "$stage/arith-shiftr.patch" "$here/joint_build/main.c" "$data/"
    fi
    if [ -n "$opt_out" ]; then
        if [ -z "$opt_build" ] || [ -z "$opt_gmp" ]; then proof_die 'specify a fresh --build and --gmp'; fi
        if ! absent "$opt_out" || ! absent "$opt_build"; then proof_die 'use new folders'; fi
        joint_compile "$build" "$stage" "$opt_gmp" "$opt_build"
        linked=$(sha "$opt_build/armv9")
        [ "$linked" = "$(joint_pin "$build" executable)" ] || proof_die "unexpected full link $linked"
        joint_verify "$build" "$opt_build" "$stage"
        program=$(CDPATH='' cd -- "$opt_build" && pwd -P)/armv9
        (ulimit -t 30; exec "$program" --help) </dev/null >"$work/help.txt" 2>&1 ||
            proof_die 'the emulator did not print its interface'
    else
        [ -z "$opt_build" ] || joint_verify "$build" "$opt_build" "$stage"
        [ "$build" = policy ] || take "$opt_archive/help.txt" "$work/help.txt" 65536
    fi
    if [ -n "$opt_out" ] || [ "$build" = combined ]; then
        same "$(sha "$work/help.txt")" "$(joint_pin policy interface)" || proof_die 'wrong emulator interface'
    fi
    [ "$build" = policy ] || combined_manifest
    if [ -n "$opt_archive" ] && [ "$(ls -A "$opt_archive")" != "$(ls -A "$data")" ]; then
        proof_die 'wrong build inventory'
    fi
    deliver "$(joint_pin "$build" report)"
}

combined_manifest() {
    cp "$work/help.txt" "$data/help.txt"
    json "$work/report" '{"original":$1/original,"originalRuntime":$1/originalRuntime,"model":$1/model,
        "executable":$1/executable,"object":$1/object,"runtime":$2/runtime,"comparison":$3}' \
        "$here/joint_build/profile.json" "$here/constraint_guards/profile.json" "$work/comparison"
    identity=$(proof_archive seal compact "$data" "$work/report")
    echo "Joint build $identity $(jq .functions "$work/comparison") generated definitions"
    [ "$identity" = "$(joint_pin combined report)" ] || proof_die 'different integrated build report'
}

policy_manifest() {
    proof_call "$work/manifest" constraint_guards manifest "$here/constraint_guards/profile.json" \
        "$stage/rows.json" "$stage/constraints.patch"
    proof_split "$work/manifest" "$data/rules.json" "$data/report.json"
    cp "$stage/constraints.patch" "$data/"
    identity=$(sha "$data/report.json")
    echo "Policy $identity $(jq length "$stage/rules.json") changed keys"
    [ "$identity" = "$(joint_pin policy report)" ] || proof_die 'different policy report'
}

# Keep the reverse edit, enum comparison, fallback and return path readers
# independent of the combined guard and receipt reader.
constraints() {
    guards=$here/constraint_guards
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    spans=$work/policy.spans
    proof_call "$spans" compiler_views index "$stage/armv9.c"
    jq -c --slurpfile p "$guards/profile.json" --slurpfile r "$stage/rules.json" \
        '.[$p[0].call]+[$r[0]]' "$spans" >"$work/edit"
    proof_call "$work/prior" constraint_guards recover "$work/edit" "$stage/armv9.c" "$stage/joint.c"
    for name in Unpredictable Constraint; do
        echo "[\"$name\"]" >"$work/type"
        proof_call "$work/$name" execution_abi enums "$work/type" "$stage/source.sail" "$stage/armv9.c"
    done
    echo '["zundefined_Constraint","z__UNKNOWN_Constraint","zALUExceptionReturn"]' >"$work/names"
    proof_call "$work/bodies" joint_build bodies "$work/names" "$spans" "$stage/armv9.c"
    json "$work/choices" '[$1/names,[$2/zundefined_Constraint,$2/z__UNKNOWN_Constraint,%3],$4/Constraint/0]' \
        "$guards/profile.json" "$work/bodies" "$work/prior" "$work/Constraint"
    proof_call "$work/checked" observations choices "$work/choices" "$stage/source.sail" "$stage/armv9.c"

    jq -c '.zALUExceptionReturn|gsub("^\\s+|\\s+$";"")' "$work/bodies" >"$work/alu"
    proof_call "$work/expanded" decoder_syntax expand "$work/alu"
    jq -c '[rtrimstr("\n")|split("\n")]' "$work/expanded" >"$work/lines"
    proof_call "$work/exits" decoder_exits earlier "$work/lines"
    jq -j . "$work/alu" >"$work/alu.c"
    json "$work/observations" '[$1/Unpredictable,$2/Constraint,#3,$4/0]' \
        "$work/Unpredictable" "$work/Constraint" "$work/alu.c" "$work/exits"
    jq -c 'to_entries|map([.key]+.value)' "$spans" >"$work/ranges"
    proof_call "$work/reply" constraint_guards proof "$guards/profile.json" "$guards/claims.json" \
        "$stage/rows.json" "$work/observations" "$work/ranges" "$stage/source.sail" "$stage/armv9.c" \
        "$stage/lib/sail.h" "$stage/lib/sail_failure.c" "$guards/ALUExceptionReturn.sail" \
        "$guards/ConstraintRows.lean.in"
    proof_split "$work/reply" "$work/header" "$data/ConstraintRows.lean"
    proof_place "$here/IntegratedPolicy.lean" IntegratedPolicy.lean
    proof_archive tables "$work/header" /0 "$data" >/dev/null
    proof_json "$work/header" /1 >"$work/report"
    show "$work/report"
    json "$work/claims" '{"imports":$1/imports,"negative":$1/controls}' "$guards/claims.json"
    seal_report "$(joint_pin policy constraints)" "$work/report" "$work/claims" 1 ''
}

# Check the positive block-size candidate for the four MOPS execution bodies.
mops() {
    host_options 'packet arm inner values object gmp lean-bin out archive' '' 'packet arm inner values' "$@"
    if [ -n "$opt_out" ] && [ -z "$opt_lean_bin" ] || [ -z "$opt_out" ] && [ -n "$opt_lean_bin" ]; then
        proof_die 'use --lean-bin with --out'
    fi
    choices=$here/choice_trials
    plan=$choices/choices.json
    proof_pinned values "$opt_values" "$(effect_pin values)"
    proof_json "$plan" /targets >"$stage/targets"
    targets=$(jq -r '.[]' "$stage/targets")
    set --
    n=0
    for target in $targets; do
        proof_json "$parent/values/targets.json" "/$target" >"$stage/program"
        proof_call "$stage/variant$n" choice_trials bind "$n" "$stage/program"
        set -- "$@" "$target" "$stage/variant$n"
        n=$((n+1))
    done
    proof_archive object "$@" >"$stage/variants"
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    proof_call "$stage/parameters" json_packets column "$stage/targets" "$stage/signatures.json#/parameters"
    json "$stage/request" '[$1,$2]' "$stage/parameters" "$stage/labels.json"
    proof_call "$stage/sites" choice_trials sites "$plan" "$stage/request"
    spans=$stage/original.spans
    model=$stage/original.c
    proof_call "$stage/names" json_packets keys "$plan" /alignment
    proof_call "$stage/request" joint_build bodies "$stage/names" "$spans" "$model"
    proof_call "$stage/alignment" choice_trials alignment "$plan" "$stage/request"
    jq -c --slurpfile plan "$plan" '. as $s|[$plan[0].choices[]|$s[.]]' "$spans" >"$stage/regions"
    proof_call "$stage/reply" choice_trials patch "$plan" "$stage/regions" "$model"
    proof_split "$stage/reply" "$stage/definitions" "$data/choices.patch"
    proof_call "$stage/request" json_packets column "$stage/targets" "$stage/c.json"
    json "$stage/bodies" '[$1/1,$2]' "$stage/definitions" "$stage/request"
    proof_call "$data/driver.c" choice_trials driver "$plan" "$stage/bodies" "$model" \
        "$choices/Prelude.c.in" "$choices/Observer.c.in" "$choices/Run.c.in" "$choices/Main.c.in"
    proof_call "$stage/reply" choice_trials trials
    proof_split "$stage/reply" "$stage/header" "$stage/inputs"
    runtime_facts "$opt_packet" "$stage"
    premises
    if [ -n "$opt_archive" ]; then
        take "$opt_archive/observed.bin" "$data/observed.bin" 4194304
        proof_archive read "$opt_archive/report.json" 1048576 "$(proof_value "$plan" /report)" \
            >"$stage/recorded" || exit 1
        linked=$(proof_value "$stage/recorded" /executable)
    else
        if [ -z "$opt_object" ] || [ -z "$opt_gmp" ]; then proof_die 'supply --object and --gmp'; fi
        boot_link "$opt_packet" "$opt_object" "$opt_gmp" /usr/bin/clang features "$data/driver.c" \
            "$stage/inputs" "$data/observed.bin"
    fi
    proof_call "$stage/counts" choice_trials verify "$data/observed.bin"
    sites=$(proof_archive count "$stage/sites")
    printf '{"model":"%s","values":"%s","object":"%s","executable":"%s","inputs":"%s","records":%s,"calls":%s,"positions":%s}\n' \
        "$(stage_pin formals/model)" "$(effect_pin values)" "$(proof_value "$effect_plan" /object)" "$linked" \
        "$(sha "$stage/inputs")" "$(($(wc -c <"$data/observed.bin")/32))" "$sites" "$((5*sites))" >"$stage/facts"
    json "$stage/more" '{"runtime":$1,"counts":$2,"patched":$3/0}' "$stage/runtime" "$stage/counts" "$stage/definitions"
    proof_call "$stage/report" json_packets merge "$stage/facts" "$stage/more"
    json "$stage/tables" '{"targets":$1,"sites":$2,"variants":$3,"alignment":$4}' "$stage/targets" \
        "$stage/sites" "$stage/variants" "$stage/alignment"
    spread "$stage/tables" "$data"
    proof_place "$here/EffectMopsChoice.lean" EffectMopsChoice.lean
    json "$stage/plan" '{"imports":"import EffectMopsChoice","negative":$1/negative}' "$plan"
    seal_report "$(proof_value "$plan" /report)" "$stage/report" "$stage/plan" 1 ''
}

# Check the source premises of the choice in the pinned Sail and C files.
premises() {
    set --
    n=0
    for name in $(jq -r '.sail|keys[]' "$plan"); do
        n=$((n+1))
        file=$stage/arm/$(printf %03d "$(jq --arg name "$name" 'index($name)+1' "$stage/names.json")")
        json "$stage/premise$n" %1 "$file"
        set -- "$@" "$name" "$stage/premise$n"
    done
    json "$stage/names" '[$1/targets/0,$1/targets/1,"zfdiv_int"]' "$plan"
    proof_call "$stage/request" joint_build bodies "$stage/names" "$spans" "$model"
    mkdir "$stage/library"
    sh "$here/sail_library/stage.sh" "$opt_packet/inputs/releases/sail-0.19.tbz" "$stage/library/release" >/dev/null ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    take "$stage/library/release/sail.c" "$stage/sail.c" 2097152 "$(proof_value "$stage/runtime" /source)"
    json "$stage/premise0" %1 "$stage/sail.c"
    proof_archive object "$@" sail.c "$stage/premise0" >"$stage/premises"
    proof_call "$stage/files" json_packets merge "$stage/premises" "$stage/request"
    proof_call "$stage/accepted" choice_trials premises "$plan" "$stage/files"
}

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
    proof_split "$suite/reply" "$suite/framing" "$suite/body"
    size=$(proof_json "$suite/framing" /1)
    if [ "$size" -le 0 ] || [ "$size" -ge "$(wc -c <"$suite/body")" ]; then proof_die 'trial framing'; fi
    head -c "$size" "$suite/body" >"$suite/expected"
    tail -c "+$((size+1))" "$suite/body" >"$suite/driver"
    proof_json "$suite/framing" /0 >"$suite/coverage"
    [ "$trial" != exception ] || trial=a32
    observe_suite
}

# Run the linked driver on the requests or replay the recorded result.
observe_suite() {
    if [ -n "$opt_out" ]; then
        mkdir "$suite/link"
        program=$(joint_link "$build" "$opt_gmp" "$suite/driver" "$stage" "$suite/link") || exit 1
        feed "$suite/inputs" "$suite/link" 240 "$program" >"$suite/stdout" 2>"$suite/stderr" ||
            proof_die 'native trial failed'
        set -- run "$(sha "$program")" "$suite/driver" "$suite/inputs" "$suite/expected" "$suite/coverage" \
            "$suite/stdout" "$suite/stderr"
        rm "$suite/link/armv9.o" "$program"
    else
        set -- replay "$(proof_value "$stage/saved" "/trials/$trial/binary")" "$suite/driver" "$suite/inputs" \
            "$suite/expected" "$suite/coverage"
    fi
    proof_call "$stage/result.$trial" joint_trials "$@"
    results="$results $trial"
    echo "$trial $(show "$suite/coverage")"
}
# Each suite has its own folder in the private directory.
next_suite() {
    suite=$work/suites/$1
    mkdir -p "$suite"
}

# Replay joint execution suites or link them against a verified build.
trials() {
    build=$1
    shift
    host_options 'packet arm effects inner build gmp out archive' '' 'packet arm effects inner' "$@"
    reports=$here/joint_trials/reports.json
    pin=$(proof_value "$reports" "/$build")
    joint_stage "$build" "$opt_packet" "$opt_arm" "$stage"
    if [ -n "$opt_out" ]; then
        if [ -z "$opt_build" ] || [ -z "$opt_gmp" ]; then proof_die 'need --build and --gmp'; fi
        joint_verify "$build" "$opt_build" "$stage"
    else proof_archive read "$opt_archive/report.json" 1048576 "$pin" >"$stage/saved" || exit 1
    fi
    model=$stage/armv9.c
    results=
    [ "$build" = combined ] || policy_suite
    count_suite
    for name in vector predicate remaining; do vector_suite "$name"; done
    search_suite
    a32_suite
    conversion_suite
    set --
    for trial in $results; do set -- "$@" "$trial" "$stage/result.$trial"; done
    proof_archive object "$@" >"$stage/results"
    if [ "$build" = policy ]; then
        printf '{"build":"%s","previous":"%s"}\n' "$(joint_pin policy report)" \
            "$(proof_value "$reports" /combined)" >"$stage/parents"
        mode=seal-policy
        label='Policy trials'
    else
        json "$stage/parents" '{"build":$1/report,"model":$1/model,"object":$1/object,"runtime":$2/runtime}' \
            "$(joint_profile combined)" "$(joint_profile policy)"
        mode=seal
        label='Integrated trials'
    fi
    proof_call "$data/report.json" joint_trials "$mode" "$stage/parents" "$stage/results"
    echo "$label $(sha "$data/report.json")"
    deliver "$pin"
}

# The suites regenerate their requests and answers and check the archived
# observations before the joint trial reader compares both drivers.
policy_suite() {
    next_suite policy
    for name in Unpredictable Constraint; do
        echo "[\"$name\"]" >"$suite/type"
        proof_call "$suite/$name" execution_abi enums "$suite/type" "$stage/source.sail" "$model"
    done
    json "$suite/metadata" '[$1/Unpredictable,$2/Constraint,$3]' "$suite/Unpredictable" "$suite/Constraint" \
        "$stage/rules.json"
    : >"$suite/inputs"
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
    proof_split "$suite/cases" "$suite/header" "$suite/body"
    split_reply "$suite/header" "$suite/body" "$suite/inputs" "$suite/answers" || proof_die 'trial split'
    jq -c --slurpfile header "$suite/header" '[map(.source),$header[0][1]]' "$parent/effects/rows.json" >"$suite/request"
    proof_call "$suite/groups" count_sites groups "$suite/request"
    proof_call "$suite/traps" count_trials traps "$parent/effects/traps.bin"
    [ "$(cat "$suite/traps")" = 65 ] || proof_die 'unexpected trap count'
    json "$suite/metadata" "[$(proof_archive count "$parent/effects/rows.json"),\$1]" "$suite/groups"
    suite count "$suite/metadata" '' "$suite/source" "$suite/answers" "$parent/effects/effects.c" \
        "$parent/effects/traps.bin" "$parent/effects/observed.bin"
}

vector_suite() {
    next_suite "$1"
    vector_plan=$here/effect_vectors/plan.json
    if [ "$1" = vector ]; then vector_report=$(proof_value "$vector_plan" /vector/report)
    else vector_report=$(proof_value "$here/vector_tables/stages.json" "/$1/report"); fi
    proof_pinned "$1" "$opt_effects/$1" "$vector_report"
    rows=$parent/$1/rows.json
    trial_harness "$1" "$model" "$rows" "$suite/source"
    trial_records "$1" "$rows" "$suite"
    if [ "$1" = vector ]; then
        proof_pinned native "$opt_effects/vector-native" "$(proof_value "$vector_plan" /trials/report)"
        native=$parent/native
        denied=$native/traps.bin
        cp "$suite/labels" "$suite/population"
    else
        native=$parent/$1
        denied=$native/denied.bin
        jq -c '[(map(.[0])|unique|length),length]' "$suite/labels" >"$suite/population"
    fi
    proof_call "$suite/verified" vector_tables "verify-$1" "$suite/population" "$suite/expected" \
        "$native/observed.bin" "$denied"
    printf '[%s,%s]\n' "$(proof_archive count "$rows")" "$(proof_archive count "$suite/labels")" >"$suite/metadata"
    mv "$suite/expected" "$suite/answers"
    suite "$1" "$suite/metadata" '' "$suite/source" "$suite/answers" "$native/driver.c" "$denied"
}

search_suite() {
    next_suite search
    search=$here/effect_programs/pnext.json
    proof_pinned search "$opt_effects/search" "$(proof_value "$search" /report)"
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$(stage_pin formals/report)"
    proof_json "$parent/formals/signatures.json" "/$(proof_value "$search" /target)" >"$suite/signature"
    proof_call "$suite/row" effect_programs search-driver "$search" "$suite/signature"
    json "$suite/rows" '[$1]' "$suite/row"
    trial_harness search "$model" "$suite/rows" "$suite/source"
    proof_json "$suite/signature" /finite >"$suite/finite"
    trial_records search "$suite/finite" "$suite"
    proof_call "$suite/offsets" vector_tables verify-search "$suite/expected" "$parent/search/observed.bin"
    echo '{}' >"$suite/metadata"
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
    proof_split "$suite/reply" "$suite/header" "$suite/body"
    split_reply "$suite/header" "$suite/body" "$suite/inputs" "$suite/answers" || proof_die 'conversion trial framing'
    json "$suite/metadata" '{"inside":$1/2,"outside":$1/3}' "$suite/header"
    suite lp64 "$suite/metadata" '' "$here/conversion_trials/trial.c.in" "$suite/answers"
}

case ${1:-} in
--run-policy) shift; build policy "$@" ;;
--run-mops) shift; mops "$@" ;;
--trials) shift; trials combined "$@" ;;
--policy-trials) shift; trials policy "$@" ;;
*) build combined "$@" ;;
esac
finished=yes
