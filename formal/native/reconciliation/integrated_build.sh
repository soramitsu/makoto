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
# shellcheck source=joint_suites.sh
. "$here/joint_suites.sh"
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
    trial_suites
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

case ${1:-} in
--run-policy) shift; build policy "$@" ;;
--run-mops) shift; mops "$@" ;;
--trials) shift; trials combined "$@" ;;
--policy-trials) shift; trials policy "$@" ;;
*) build combined "$@" ;;
esac
finished=yes
