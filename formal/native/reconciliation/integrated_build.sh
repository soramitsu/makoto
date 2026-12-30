#!/bin/sh
# Materialize, compile and verify the combined Armv9.4-A and Sail 0.19 repairs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_build.sh [--run-policy] --packet DIR --arm DIR [--build DIR]'
    echo '       [--gmp DIR] (--archive DIR | --out DIR)'
    echo '       integrated_build.sh --run-policy --constraints --packet DIR --arm DIR'
    echo '       (--archive DIR | --out DIR --lean-bin DIR)'
}
# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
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
        "$(CDPATH='' cd -- "$opt_build" && pwd -P)/armv9" --help </dev/null >"$work/help.txt" 2>&1 ||
            proof_die 'the emulator did not print its interface'
    else
        [ -z "$opt_build" ] || joint_verify "$build" "$opt_build" "$stage"
        [ "$build" = policy ] || take "$opt_archive/help.txt" "$work/help.txt" 65536
    fi
    if [ -n "$opt_out" ] || [ "$build" = combined ]; then
        [ "$(sha "$work/help.txt")" = "$(joint_pin policy interface)" ] || proof_die 'wrong emulator interface'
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
    cat "$work/report"
    json "$work/claims" '{"imports":$1/imports,"negative":$1/controls}' "$guards/claims.json"
    seal_report "$(joint_pin policy constraints)" "$work/report" "$work/claims" 1 ''
}

case ${1:-} in
--run-policy) shift; build policy "$@" ;;
*) build combined "$@" ;;
esac
