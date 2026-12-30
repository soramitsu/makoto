#!/usr/bin/env bash
# Read each batch and generate its Lean sources in an isolated directory.
# shellcheck source=count_sources.sh
source "$(dirname "$0")/count_sources.sh"

batch_init() {
    count_init
    image=${MACHO_IMAGE:-$(build_reader image)}
    adapter=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
    schedule=${LEAN_SCHEDULE:-$(build_reader lean_schedule)}
    walk=${BATCH_WALK:-$(build_reader batch_walk)}
    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
}

selection_parts() {
    local dir=$1
    cp "$2" "$dir/measure"
    "$image" code "$dir/measure" "$work/selectors" >"$dir/code"
    "$checks" select-parts "$here" "$archive" "$dir" >"$dir/addresses"
    read -r start target <"$dir/addresses"
}

batch_driver() {
    local dir=$1 caller=$1/caller base wrapper panic depth mode=lift
    if [[ ${2:-} ]]; then mode=lift-controls; fi
    mkdir "$caller"
    "$image" index "$dir/measure" >"$dir/index"
    "$timed" caller-select "$dir/measure" "$dir/index" >"$caller/keys"
    "$image" code "$dir/measure" "$caller/keys" >"$caller/code"
    "$checks" parts "$caller" >"$caller/addresses"
    read -r base wrapper panic <"$caller/addresses"
    depth=$("$timed" frame "$dir/body")
    "$timed" "$mode" "$caller/body" "$base" "$wrapper" "$panic" "$here/Timed.lean.in" "$depth" >"$dir/driver"
}

batch_bind() {
    local dir=$1 first=$2
    "$adapter" project "$start" "$target" "$dir/bridge" >"$dir/adapter"
    if [[ $dir == "$first" ]]; then
        "$adapter" wrapper "$start" "$target" "$dir/bridge" "$here/Wrapper.lean.in" >"$dir/Wrapper"
    fi
    batch_driver "$dir" "${3:-}"
    "$baseline" proof-driver "$here" "$first" "$dir" >"$dir/binding"
    "$schedule" driver "$dir/timed" "$dir/start" "$here/Wrapper.lean.in" "$dir/guard" \
        "$dir/harness" "$first/Wrapper" "$first/harness" >"$dir/bound"
}

batch_body() {
    local key=$1 dir=$2 title=$3 first=$4
    "$walk" "emit-$key" "$dir/body" "$here/${title}Linked.lean.in" >"$dir/emit"
    "$baseline" proof-machine "$here" "$first" "$dir" >"$dir/stats"
    "$batch" image "$dir/body" "$here/${title}Execution.lean.in" "$dir/entry" "$dir/iteration" >"$dir/execution"
}

# Interpret the same immutable Core and linked bytes independently for the
# carry proof and the comparison. The join below checks both shared modules.
batch_original() {
    local dir=$1 run=$2 joined=$3 tree core
    "$baseline" proof-pins "$here" "$dir" "$dir" >"$dir/pins"
    read -r tree core <"$dir/pins"
    "$baseline" source "$run/package" "$here/baseline_checks/syntax.json" "$tree" "$core" >"$dir/checked"
    cp "$run/package/target/release/niue_fee_reconciliation" "$dir/core"
    "$baseline" proof-baseline "$here" "$dir" "$dir"
    "$rows" scalar baseline "$dir/program" >"$dir/related"
    "$baseline" proof-original "$here" "$dir" "$dir" >"$dir/shape"
    "$rows" baseline-module "$dir/terms" "$here/CoreRow.lean.in" "$work/empty" >"$dir/first-module"
    selection_parts "$dir" "$run/measure"
    "$walk" emit-baseline "$dir/body" "$here/Linked.lean.in" >"$dir/first-emit"
    tail -n +2 "$dir/first-emit" >"$dir/first-linked"
    if [[ $joined ]]; then
        cp "$run/manifest.json" "$dir/"
        "$rows" baseline-module "$dir/terms" "$here/CoreRow.lean.in" "$work/empty" >"$dir/module"
        batch_body baseline "$dir" '' "$dir"
        "$walk" baseline "$dir/body" >"$dir/lift"
        head -n 1 "$dir/emit" | tr -d '\n' >"$dir/header"
        cmp "$dir/header" "$dir/lift"
        batch_bind "$dir" "$dir" "${4:-}"
    fi
}

batch_variant() {
    local key=$1 dir=$2 run=$3 first=$4 joined=$5 edits=$6
    local title=Carry controls=carry relation=related summary=proof-related
    if [[ $key == payment ]]; then title=Pay; controls=pay; fi
    if [[ $edits ]]; then relation=related-controls; summary=proof-edits; fi
    cp "$run/package/target/release/niue_fee_reconciliation" "$dir/core"
    "$baseline" "proof-$key" "$here" "$first" "$dir" >"$dir/restored"
    if [[ $key == payment ]]; then
        "$rows" payment-check "$dir/one" "$here/delta_rows/payment.json" >"$dir/payment-check"
    fi
    "$rows" carry-check "$dir/add" "$first/add" "$here/delta_rows/program.json" >"$dir/carry-check"
    "$baseline" syntax "$dir/restored" "$here/baseline_checks/syntax.json" >"$dir/syntax"
    "$rows" "$relation" "$key" "$dir/program" "$first/program" "$here/${title}Core.lean.in" >"$dir/related"
    "$baseline" "$summary" "$here" "$first" "$dir" >"$dir/shape"
    selection_parts "$dir" "$run/measure"
    batch_body "$key" "$dir" "$title" "$first"
    if [[ $edits ]]; then
        "$batch" "$controls" "$dir/body" "$here/${title}Controls.lean.in" >"$dir/changes"
    fi
    if [[ $joined ]]; then
        cp "$run/manifest.json" "$dir/"
        cmp "$dir/body" "$dir/linked-reference"
        batch_bind "$dir" "$first"
    fi
}

batch_sources() {
    local family=$1 root=$2 dir=$3 out=$4 first=$3/original joined='' edits=''
    local batch
    batch=${BATCH_CONTROLS:-$(build_reader batch_controls)}
    if [[ $family == payment || $family == compare ]]; then
        joined=yes
    elif [[ $family == mutations ]]; then edits=yes; fi
    printf '%s' "$family" >"$dir/mode"
    mkdir "$dir/shared" "$first"
    batch_original "$first" "$root/run" "$joined"
    batch_variant carry "$dir/carry" "$root/carry" "$first" "$joined" "$edits"
    if [[ $family == payment ]]; then
        batch_variant payment "$dir/payment" "$root/pay-run" "$first" "$joined" yes
    fi
    "$baseline" proof-stage "$here" "$dir" "$out" >"$dir/prior"
    if [[ $joined ]]; then
        "$schedule" join "$dir/before" "$dir/after" "$dir/names" >"$dir/order"
        if [[ $family == payment ]]; then cat "$dir/later" >>"$dir/order"; fi
    else
        cp "$dir/names" "$dir/order"
    fi
}

# All releases pass the independent source and receipt checks before the
# proof readers use any linked bytes or generated Core functions.
batch_suite() {
    local family=$1 root=$2 tools=$3 dir=$4 out=$5 run total label folder
    local -a runs
    baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
    rows=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
    transitions=${GOAL_TRANSITIONS:-$(build_reader goal_transitions)}
    mkdir "$dir"
    benchmark mixes --recipe >"$dir/recipe"
    "$baseline" inputs "$root/run" "$tools" 844 "$dir/recipe" >"$dir/original-manifest"
    runs=(carry)
    if [[ $family == payment || $family == compare ]]; then
        timed=${TIMED_CLOSURE:-$(build_reader timed_closure)}
        if [[ $family == payment ]]; then runs+=(payment); fi
    fi
    for run in "${runs[@]}"; do
        if [[ $run == payment ]]; then
            folder=$root/pay-run total=1162 label=pay
        else
            folder=$root/carry total=839 label=carry
        fi
        mkdir "$dir/$run"
        "$baseline" inputs "$folder" "$tools" "$total" "$dir/recipe" >"$dir/$run/manifest"
        benchmark "$label" "$root/run" "$work/expected-$run"
        "$transitions" project "$run" "$catalog" "$folder/package" \
            "$work/expected-$run" "$root/run/package" >"$dir/$run/projection"
        if [[ $family == payment || $family == compare ]]; then
            benchmark mixes "$folder" "--$label" --check-inputs >"$dir/$run/linked-reference"
        fi
    done
    batch_sources "$family" "$root" "$dir" "$out"
}
