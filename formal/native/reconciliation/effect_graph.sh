#!/bin/sh
# Project the execution effects of every target reached from the inner
# decoders. The readers named below check each table. This script passes
# their documents on, runs Lean and compares the archive.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: effect_graph.sh --packet DIR --arm DIR --inner DIR OUTPUT'
    echo '       effect_graph.sh --run-values --packet DIR --arm DIR --inner DIR --graph DIR OUTPUT'
    echo '       effect_graph.sh --run-runtime --packet DIR --arm DIR --inner DIR --values DIR OUTPUT'
    echo '       effect_graph.sh (--run-widths | --run-ranges) --packet DIR --arm DIR --inner DIR'
    echo '                       --values DIR --runtime DIR OUTPUT'
    echo '       effect_graph.sh --joint --packet DIR --arm DIR --effects DIR --inner DIR OUTPUT'
    echo '       effect_graph.sh --conversion --packet DIR --ranges DIR [--object FILE --gmp DIR'
    echo '                       [--clang FILE]] (--archive DIR | --out DIR)'
    echo 'OUTPUT is --archive DIR, or --out DIR --lean-bin DIR [--jobs N].'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
stage=$work/stage
data=$work/data
mkdir "$stage"

options() {
    wanted=$1
    shift
    host_options "$wanted lean-bin jobs out archive" '' "$wanted" "$@"
    opt_jobs=${opt_jobs:-1}
}
parents() {
    for name do
        case $name in
        graph | values) proof_pinned "$name" "$(eval "echo \"\$opt_$name\"")" "$(effect_pin "$name")" ;;
        runtime) proof_pinned runtime "$opt_runtime" "$(proof_value "$here/word_checks/proofs.json" /runtime/report)" ;;
        effects) proof_pinned effects "$opt_inner/effects" "$(stage_pin effects/report)" ;;
        esac
    done
}
# identities NAME DIGEST ... prints the first members of a report.
identities() {
    printf '{'
    comma=
    while [ "$#" -gt 0 ]; do
        printf '%s"%s":"%s"' "$comma" "$1" "$2"
        comma=,
        shift 2
    done
    printf '}\n'
}
# report IDENTITIES FACTS joins two objects in member order.
report() { jq -c --slurpfile facts "$2" '. + $facts[0]' "$1" >"$stage/report"; }
model=$(stage_pin formals/model)
signatures=$(stage_pin formals/report)
joined=$(stage_pin join/report)

graph() {
    options 'packet arm inner' "$@"
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    effect_parse "$stage"
    effect_evidence "$stage"
    proof_call "$stage/rows" json_packets rows "$stage/keys.json" - "$stage/targets"
    json "$stage/packet" '[$1,$2]' "$stage/graphs" "$stage/rows"
    proof_call "$stage/module" effect_flow rows "$stage/packet" "$here/effect_flow/Rows.lean.in"
    proof_split "$stage/module" "$stage/header" "$data/EffectRows.lean"
    proof_place "$here/EffectGraph.lean" EffectGraph.lean
    identities model "$model" signatures "$signatures" join "$joined" >"$stage/ids"
    proof_call "$stage/reply" effect_tables graph "$effect_plan" "$stage/ids" "$stage/labels.json" \
        "$stage/words" "$stage/evidence" "$stage/header"
    finish "$effect_plan" /graph
}

# The reply has the tables on its first line and the report on the second.
finish() {
    proof_split "$stage/reply" "$stage/tables" "$stage/report"
    spread "$stage/tables" "$data"
    show "$stage/report"
    proof_json "$1" "$2" >"$stage/plan"
    seal_report "$(proof_value "$1" "$2/report")" "$stage/report" "$stage/plan" "$opt_jobs" ''
}

values() {
    options 'packet arm inner graph' "$@"
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    parents graph effects
    cp "$parent/graph/graphs.json" "$stage/graphs"
    cp "$parent/graph/targets.json" "$stage/targets"
    proof_call "$stage/compared" effect_tables remaining "$effect_plan" "$stage/signatures.json" \
        "$stage/targets" "$parent/effects/targets.json"
    effect_parse "$stage"
    effect_compare "$stage" "$stage/compared"
    value_controls
    effect_programs "$stage" "$stage/compared" "$data/EffectValueRows.lean"
    proof_place "$here/EffectProgram.lean" EffectProgram.lean
    identities model "$model" signatures "$signatures" join "$joined" \
        graph "$(effect_pin graph)" prior "$(stage_pin effects/report)" >"$stage/ids"
    proof_call "$stage/reply" effect_tables values "$effect_plan" "$stage/ids" "$stage/traces" \
        "$stage/comparison" "$stage/header" "$stage/controls"
    finish "$effect_plan" /values
}

# A changed body must be rejected or give another trace. Every malformed
# trace must be rejected by the scope reader.
value_controls() {
    edits=$here/effect_scope/edits.json
    rejects=$here/effect_scope/rejects.json
    [ "$(proof_archive count "$edits") $(proof_archive count "$rejects")" = '9 4' ] || proof_die 'value controls'
    mkdir "$stage/control"
    control=$stage/control/current
    set --
    for i in 0 1 2 3 4 5 6 7 8; do
        proof_json "$edits" "/$i" >"$control.edit"
        key=$(proof_value "$control.edit" /0)
        if [ "$(proof_json "$control.edit" /1)" = true ]; then language=c side=1; else language=sail side=0; fi
        proof_call "$control.text" json_packets text "$stage/$language.json" "/$key"
        json "$control.request" '[[%1,$2/2,$2/3]]' "$control.text" "$control.edit"
        proof_call "$control.changed" effect_scope edits "$control.request"
        json "$control.texts" "{\"$key\":\$1/0}" "$control.changed"
        effect_trees "$language" "$control.texts" "$control.lines"
        proof_call "$control.keys" json_packets keys "$control.texts"
        effect_named "$control.keys" "$control.lines" "$control.tree"
        proof_json "$stage/pairs" "/$key/$side" >"$control.before"
        control effect_terms "$language" "$stage" "$control.keys" "$control.tree" "$control.terms"
        if [ "$accepted" = true ]; then
            proof_json "$control.terms" /1 >"$control.after"
            if unchanged "$control.before" "$control.after"; then
                proof_die "undetected $(proof_value "$control.edit" /2)"
            fi
        fi
        rm -f "$control.terms"
        json "$stage/control/$i" '[$1/0,$1/2,$1/3]' "$control.edit"
        set -- "$@" "$stage/control/$i"
    done
    for i in 0 1 2 3; do
        proof_json "$rejects" "/$i" >"$stage/control/reject$i"
        json "$control.request" '[[1,$1/1]]' "$stage/control/reject$i"
        refuses effect_scope scope "$control.request" ||
            proof_die "accepted $(proof_value "$stage/control/reject$i" /0)"
        set -- "$@" "$stage/control/reject$i"
    done
    proof_archive array "$@" >"$stage/controls"
}

# Check the fixed-width evidence of the value projection.
words() {
    kind=$1
    shift
    plan=$here/word_checks/proofs.json
    if [ "$kind" = runtime ]; then options 'packet arm inner values' "$@"
    else options 'packet arm inner values runtime' "$@"
    fi
    parents values
    [ "$kind" = runtime ] || parents runtime
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    proof_call "$stage/compared" json_packets keys "$parent/values/targets.json"
    if [ "$kind" = runtime ]; then
        proof_call "$stage/rows" json_packets rows "$stage/compared" - "$stage/signatures.json" \
            "$stage/sail.json" "$stage/c.json"
        proof_call "$stage/masked" json_packets keys "$parent/values/widths.json"
        proof_call "$stage/widths" json_packets rows "$stage/masked" - "$parent/values/widths.json"
        json "$stage/packet" '[$1,$2,$3]' "$stage/widths" "$parent/values/actions.json" "$stage/rows"
        printf '["zCPYSizzeChoice","zSETSizzeChoice"]' >"$stage/names"
        proof_call "$stage/bodies" joint_build bodies "$stage/names" "$stage/original.spans" "$stage/original.c"
        stubs=$(jq -r 'index("src/stubs.sail")+1' "$stage/names.json")
        json "$stage/choices" '[%1,$2]' "$stage/arm/$(printf %03d "$stubs")" "$stage/bodies"
        set -- Runtime "$stage/choices"
    else
        proof_call "$stage/rows" json_packets rows "$stage/compared" - "$stage/c.json"
        proof_call "$stage/selected" json_packets object "$stage/rows"
        effect_trees c "$stage/selected" "$stage/c.trees"
        proof_call "$stage/packet" json_packets rows "$stage/compared" - "$stage/signatures.json" \
            "$stage/sail.json" "$stage/c.json" "+$stage/c.trees" "$parent/values/targets.json"
        set -- Widths
    fi
    template=$here/word_checks/$1.lean.in
    shift
    proof_call "$stage/reply" word_checks "$kind-report" "$stage/packet" "$template" "$@"
    proof_split "$stage/reply" "$stage/header" "$stage/module"
    proof_json "$stage/header" /1 >"$stage/tables"
    spread "$stage/tables" "$data"
    jq -c '.[0]' "$stage/header" >"$stage/facts"
    proof_place "$parent/values/EffectProgram.lean" EffectProgram.lean
    pin=$(effect_pin values)
    if [ "$kind" = runtime ]; then
        proof_place "$here/EffectRuntime.lean" EffectRuntime.lean
        proof_place "$stage/module" EffectRuntimeRows.lean
        identities model "$model" values "$pin" >"$stage/ids"
        report "$stage/ids" "$stage/facts"
        show "$stage/report"
    else
        proof_place "$parent/runtime/EffectRuntime.lean" EffectRuntime.lean
        proof_place "$stage/module" EffectWidthRows.lean
        identities values "$pin" runtime "$(proof_value "$plan" /runtime/report)" >"$stage/ids"
        report "$stage/ids" "$stage/facts"
        jq -r '"\(.targets) \(.conversions) fixed-width sites"' "$stage/report"
    fi
    proof_json "$plan" "/$kind" >"$stage/plan"
    seal_report "$(proof_value "$plan" "/$kind/report")" "$stage/report" "$stage/plan" "$opt_jobs" ''
}

# Propagate bounds to the machine integer narrowing visits.
ranges() {
    options 'packet arm inner values runtime' "$@"
    parents runtime values
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    proof_call "$stage/compared" json_packets keys "$parent/values/targets.json"
    proof_archive strings "$stage"/arm/* >"$stage/source"
    proof_call "$stage/bodies" json_packets column "$stage/compared" "$stage/c.json"
    json "$stage/packet" '[$1,$2]' "$stage/source" "$stage/bodies"
    proof_call "$stage/total" effect_bounds inventory "$stage/packet"
    effect_parse "$stage"
    effect_ranges
    printf '%s\n' "$(cat "$stage/guards")" >"$data/guards.json"
    identities values "$(effect_pin values)" runtime \
        "$(proof_value "$here/word_checks/proofs.json" /runtime/report)" join "$joined" >"$stage/ids"
    report "$stage/ids" "$stage/facts"
    show "$stage/report"
    spread "$stage/tables" "$data"
    proof_place "$parent/runtime/EffectProgram.lean" EffectProgram.lean
    proof_place "$parent/runtime/EffectRuntime.lean" EffectRuntime.lean
    proof_place "$here/EffectRanges.lean" EffectRanges.lean
    proof_json "$stage/tables" /patterns >"$stage/patterns"
    proof_call "$data/EffectRangeRows.lean" conversion_trials lean "$stage/patterns" \
        "$here/conversion_trials/Prelude.lean.in" "$here/conversion_trials/Converted.lean.in"
    bounds=$here/effect_bounds/proof.json
    seal_report "$(proof_value "$bounds" /report)" "$stage/report" "$bounds" "$opt_jobs" ''
}

# Count the narrowing calls in the trees independently of the visitor in
# effect_flow. The bounds reader compares the two totals.
effect_ranges() {
    proof_call "$stage/casts" effect_tables casts "$stage/c.trees"
    effect_named "$stage/keys.json" "$stage/casts" "$stage/counts"
    proof_call "$stage/declarations" json_packets rows "$stage/compared" - "$stage/signatures.json" \
        "$parent/values/targets.json" "$stage/counts"
    effect_terms c "$stage" "$stage/compared" "$stage/c.tree" "$stage/c.terms"
    json "$stage/packet" '[$1,$2,$3,$4]' "$stage/total" "$stage/declarations" "$stage/labels.json" \
        "$parent/join/sites.json"
    proof_call "$stage/audit" effect_bounds audit "$stage/packet" "$stage/c.terms.reply"
    sed -n 1p "$stage/audit" >"$stage/facts"
    sed -n 2p "$stage/audit" >"$stage/guards"
    tail -n +3 "$stage/audit" >"$stage/tables"
}

# Link the LP64 conversion observer or check its recorded result.
conversion() {
    host_options 'packet ranges object gmp clang out archive' '' 'packet ranges' "$@"
    trials=$here/conversion_trials
    bounds=$here/effect_bounds/proof.json
    proof_pinned ranges "$opt_ranges" "$(proof_value "$bounds" /report)"
    boot_library "$opt_packet" "$stage/lib"
    proof_call "$stage/patch" a32_runtime patch "$stage/lib/sail.c"
    patterns=$parent/ranges/patterns.json
    proof_call "$stage/reply" conversion_trials check "$patterns" "$stage/lib/sail.c" \
        "$stage/lib/sail.h" "$trials/convert.c.in"
    proof_split "$stage/reply" "$stage/header" "$stage/body"
    split_reply "$stage/header" "$stage/body" "$data/inputs.txt" "$data/results.txt" ||
        proof_die 'conversion trial framing'
    cp "$trials/trial.c.in" "$data/trial.c"
    pin=$(proof_value "$bounds" /conversion)
    if [ -n "$opt_out" ]; then
        if [ -z "$opt_object" ] || [ -z "$opt_gmp" ]; then proof_die 'supply --object and --gmp'; fi
        boot_link "$opt_packet" "$opt_object" "$opt_gmp" "${opt_clang:-/usr/bin/clang}" trial \
            "$data/trial.c" "$data/inputs.txt" "$stage/observed"
        cmp -s "$stage/observed" "$data/results.txt" || proof_die 'native conversion mismatch'
    else
        proof_archive read "$opt_archive/report.json" 65536 "$pin" >"$stage/recorded" || exit 1
        linked=$(proof_value "$stage/recorded" /exe)
    fi
    printf '["%s","%s","%s","%s"]\n' "$(proof_value "$effect_plan" /object)" "$linked" \
        "$(joint_pin combined originalRuntime)" "$(proof_value "$bounds" /report)" >"$stage/ids"
    proof_call "$data/report.json" conversion_trials report "$patterns" "$stage/ids" "$data/trial.c"
    echo "LP64 $(sha "$data/report.json") $(jq -r '"\(.[1]) endpoints \(.[2]) round trips \(.[3]) outside"' "$stage/header")"
    [ -z "$opt_out" ] || [ -d "$(dirname "$opt_out")" ] || proof_die 'missing conversion output directory'
    deliver "$pin"
}

# Compare the execution projections across both joint builds.
joint() {
    options 'packet arm effects inner' "$@"
    effect_sources "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    mkdir "$stage/joint"
    joint_stage policy "$opt_packet" "$opt_arm" "$stage/joint"
    proof_call "$stage/reply" joint_projection catalog "$parent/join/headers.json" "$stage/labels.json" \
        "$stage/sail.json" "$stage/joint/original.c" "$stage/joint/joint.c" "$stage/joint/armv9.c" \
        "$(joint_pin policy model)"
    proof_split "$stage/reply" "$data/definitions.json" "$stage/partition"
    rm -rf "$stage/joint" "$stage/reply"
    echo "Identical C definitions $(proof_archive count "$data/definitions.json")"
    proof_json "$stage/partition" /0 >"$stage/c.json"
    proof_json "$stage/partition" /2 >"$stage/compared"
    effect_parse "$stage"
    effect_evidence "$stage"
    joint_counts
    effect_compare "$stage" "$stage/compared"
    effect_programs "$stage" "$stage/compared" "$stage/values.lean"
    proof_pinned graph "$opt_effects/graph" "$(effect_pin graph)"
    parents effects
    proof_pinned values "$opt_effects/values" "$(effect_pin values)"
    identities build "$(joint_pin combined report)" policy "$(joint_pin policy report)" \
        signatures "$signatures" labels "$joined" graph "$(effect_pin graph)" \
        values "$(effect_pin values)" counts "$(stage_pin effects/report)" >"$stage/parents"
    json "$stage/first" '[$1,$2,$3,$4,$5/omitted,$5/writes,$6]' "$stage/graphs" "$stage/targets" \
        "$stage/reductions" "$stage/pending" "$stage/words" "$stage/earlier"
    json "$stage/second" '[$1/0,$1/1,$2/4,$1/2,$1/3]' "$stage/header" "$stage/comparison"
    set --
    for name in graphs targets reductions pending omitted writes; do set -- "$@" "$parent/graph/$name.json"; done
    set -- "$@" "$parent/effects/rows.json" "$parent/graph/sites.json"
    for name in targets symbols actions indices; do set -- "$@" "$parent/values/$name.json"; done
    proof_call "$data/report.json" joint_projection report "$stage/parents" "$data/definitions.json" \
        "$stage/labels.json" "$stage/first" "$stage/pairs" "$stage/second" "$stage/values.lean" "$@" \
        "$parent/values/EffectValueRows.lean"
    echo "Matched execution projections $(sha "$data/report.json")"
    deliver "$(effect_pin joint)"
}

# Repeat the predicate count comparison for the targets of that stage.
joint_counts() {
    proof_call "$stage/prior" json_packets lines "$stage/partition" /1
    set --
    while read -r quoted_key; do
        key=${quoted_key#\"}
        key=${key%\"}
        proof_call "$stage/text" json_packets text "$stage/c.json" "/$key"
        proof_json "$stage/sail.json" "/$key" >"$stage/body"
        printf '%s' "$key" >"$stage/key"
        proof_call "$stage/syntax" helper_syntax "$stage/key" "$stage/text"
        proof_call "$stage/plain" json_packets text "$stage/sail.json" "/$key"
        proof_call "$stage/source" vector_reader count-s "$stage/plain"
        json "$stage/request" "[\$1/$key/parameters,\$2/0,\$2/1,\$2/2]" "$stage/signatures.json" "$stage/syntax"
        proof_call "$stage/generated" vector_reader count-c "$stage/request"
        json "$stage/request" "[\"$key\",\$1/$key/3,\$1/$key/4,%2,\$3/$key/parameters,\$3/$key/finite,%4,\$5]" \
            "$stage/declarations.json" "$stage/text" "$stage/signatures.json" "$stage/source" "$stage/generated"
        proof_call "$stage/count$#" count_sites target "$stage/request"
        set -- "$@" "$stage/count$#"
    done <"$stage/prior"
    if [ "$#" = 0 ]; then echo '[]' >"$stage/earlier"; else proof_archive array "$@" >"$stage/earlier"; fi
}

case ${1:-} in
--run-values) shift; values "$@" ;;
--run-ranges) shift; ranges "$@" ;;
--run-runtime) shift; words runtime "$@" ;;
--run-widths) shift; words widths "$@" ;;
--conversion) shift; conversion "$@" ;;
--joint) shift; joint "$@" ;;
*) graph "$@" ;;
esac
finished=yes
