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
. "$here/integrated_host.sh"
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

build() {
    kind=combined
    if [ "$1" = policy ]; then
        shift
        kind=policy
        host_options 'packet arm build gmp lean-bin out archive' constraints 'packet arm' "$@"
    else
        shift
        host_options 'packet arm build gmp out archive' '' 'packet arm' "$@"
    fi
    if [ "$kind" = policy ]; then
        if [ -n "$opt_constraints" ]; then
            [ -z "$opt_gmp$opt_build" ] || die 'do not use --gmp or --build for --constraints'
            constraints
            return
        fi
        [ -z "$opt_lean_bin" ] || die 'use --lean-bin only for --constraints'
    fi
    stage=$work/stage
    items=$work/items
    mkdir "$stage" "$items"
    joint_stage "$kind" "$opt_packet" "$opt_arm" "$stage"
    if [ "$kind" = policy ]; then
        policy_manifest
        names='constraints.patch rules.json report.json'
    else
        call "$work/comparison" joint_build compare "$here/choice_trials/choices.json" \
            "$stage/original.spans" "$stage/original.c" "$stage/joint.spans" "$stage/armv9.c"
        names='choices.patch arith-shiftr.patch main.c help.txt report.json'
        cp "$stage/choices.patch" "$stage/arith-shiftr.patch" "$here/joint_build/main.c" "$items/"
    fi
    if [ -n "$opt_out" ]; then
        [ -n "$opt_build" ] && [ -n "$opt_gmp" ] || die 'specify a fresh --build and --gmp'
        absent "$opt_out" && absent "$opt_build" || die 'use new folders'
        joint_compile "$kind" "$stage" "$opt_gmp" "$opt_build"
        exe=$(sha "$opt_build/armv9")
        [ "$exe" = "$(joint_pin "$kind" executable)" ] || die "unexpected full link $exe"
        joint_verify "$kind" "$opt_build" "$stage"
        "$(CDPATH='' cd -- "$opt_build" && pwd -P)/armv9" --help </dev/null >"$work/help.txt" 2>&1 ||
            die 'emulator interface failed'
    else
        [ -z "$opt_build" ] || joint_verify "$kind" "$opt_build" "$stage"
        [ "$kind" = policy ] || take "$opt_archive/help.txt" "$work/help.txt" 65536
    fi
    if [ -n "$opt_out" ] || [ "$kind" = combined ]; then
        [ "$(sha "$work/help.txt")" = "$(joint_pin policy interface)" ] || die 'wrong emulator interface'
    fi
    if [ "$kind" = combined ]; then
        cp "$work/help.txt" "$items/help.txt"
        combined_manifest
    fi
    wrong_inventory='wrong build inventory'
    if [ -n "$opt_out" ]; then mode=out; else mode=archive; fi
    # The names above contain no spaces.
    # shellcheck disable=SC2086
    publish_files "$items" "${opt_out:-$opt_archive}" "$mode" $names
}

combined_manifest() {
    packet_json "$items/report.json" '{"original":$1/original,"originalRuntime":$1/originalRuntime,
        "model":$1/model,"executable":$1/executable,"object":$1/object,"runtime":$2/runtime,
        "comparison":$3,"files":{"choices.patch":#4,"arith-shiftr.patch":#5,"main.c":#6,"help.txt":#7}}' \
        "$here/joint_build/profile.json" "$here/constraint_guards/profile.json" "$work/comparison" \
        "$items/choices.patch" "$items/arith-shiftr.patch" "$items/main.c" "$items/help.txt"
    pin=$(sha "$items/report.json")
    echo "Joint build $pin $(jq .functions "$work/comparison") generated definitions"
    [ "$pin" = "$(joint_pin combined report)" ] || die 'different integrated build report'
}

# Keep the reverse edit, enum comparison, fallback and return path readers
# independent of the combined guard and receipt reader.
constraints() {
    stage=$work/stage
    items=$work/items
    guards=$here/constraint_guards
    mkdir "$stage" "$items" "$work/lean"
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
    policy_spans=$work/policy.spans
    call "$policy_spans" compiler_views index "$stage/armv9.c"
    jq -c --slurpfile p "$guards/profile.json" --slurpfile r "$stage/rules.json" \
        '.[$p[0].call]+[$r[0]]' "$policy_spans" >"$work/edit"
    call "$work/prior" constraint_guards recover "$work/edit" "$stage/armv9.c" "$stage/joint.c"
    for kind in Unpredictable Constraint; do
        echo "[\"$kind\"]" >"$work/type"
        call "$work/$kind" execution_abi enums "$work/type" "$stage/source.sail" "$stage/armv9.c"
    done
    echo '["zundefined_Constraint","z__UNKNOWN_Constraint","zALUExceptionReturn"]' >"$work/names"
    call "$work/bodies" joint_build bodies "$work/names" "$policy_spans" "$stage/armv9.c"
    packet_json "$work/choices" '[$1/names,[$2/zundefined_Constraint,$2/z__UNKNOWN_Constraint,%3],
        $4/Constraint/0]' "$guards/profile.json" "$work/bodies" "$work/prior" "$work/Constraint"
    call "$work/checked" observations choices "$work/choices" "$stage/source.sail" "$stage/armv9.c"

    jq -c '.zALUExceptionReturn|gsub("^\\s+|\\s+$";"")' "$work/bodies" >"$work/alu"
    call "$work/expanded" decoder_syntax expand "$work/alu"
    jq -c '[rtrimstr("\n")|split("\n")]' "$work/expanded" >"$work/lines"
    call "$work/exits" decoder_exits earlier "$work/lines"
    jq -j . "$work/alu" >"$work/alu.c"
    packet_json "$work/observations" '[$1/Unpredictable,$2/Constraint,#3,$4/0]' \
        "$work/Unpredictable" "$work/Constraint" "$work/alu.c" "$work/exits"
    jq -c 'to_entries|map([.key]+.value)' "$policy_spans" >"$work/ranges"
    call "$work/proof.reply" constraint_guards proof "$guards/profile.json" "$guards/claims.json" \
        "$stage/rows.json" "$work/observations" "$work/ranges" "$stage/source.sail" "$stage/armv9.c" \
        "$stage/lib/sail.h" "$stage/lib/sail_failure.c" "$guards/ALUExceptionReturn.sail" \
        "$guards/ConstraintRows.lean.in"
    head -n 1 "$work/proof.reply" >"$work/header"
    tail -n +2 "$work/proof.reply" >"$work/lean/ConstraintRows.lean"
    cp "$here/IntegratedPolicy.lean" "$work/lean/"
    table_items "$work/header" /0 "$items"
    call "$work/report" json_packets get "$work/header" /1
    cat "$work/report"
    packet_json "$work/claims.json" '{"imports":$1/imports,"negative":$1/controls}' "$guards/claims.json"
    seal_proof "$(joint_pin policy constraints)" "$work/lean" "$items" "$work/report" "$work/claims.json" ''
}

policy_manifest() {
    call "$work/manifest" constraint_guards manifest "$here/constraint_guards/profile.json" \
        "$stage/rows.json" "$stage/constraints.patch"
    head -n 1 "$work/manifest" >"$items/rules.json"
    tail -n +2 "$work/manifest" >"$items/report.json"
    cp "$stage/constraints.patch" "$items/"
    pin=$(sha "$items/report.json")
    echo "Policy $pin $(jq length "$stage/rules.json") changed keys"
    [ "$pin" = "$(joint_pin policy report)" ] || die 'different policy report'
}

case ${1:-} in
--run-policy) shift; build policy "$@" ;;
*) build combined "$@" ;;
esac
