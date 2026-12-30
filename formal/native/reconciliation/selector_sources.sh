#!/usr/bin/env bash
# Observe the two capacity selectors against their predecessors.
# shellcheck source=batch_sources.sh
source "$(dirname "$0")/batch_sources.sh"

selector_init() {
    batch_init
    : "${retained:=}"
    llvm=${MAKOTO_LLVM_BATCH:-${LLVM_BATCH:-$(build_reader llvm_batch)}}
}

selection_spans() {
    local dir=$1 sources=$2
    "$adapter" project "$start" "$target" "$dir/bridge" >"$dir/adapter"
    "$adapter" spans "$dir/bridge" "$sources/AdapterGuard.lean" "$sources/DescriptorMemory.lean" \
        "$sources/AdapterExit.lean" >"$dir/spans"
}

selection_entry() {
    local family=$1 dir=$2
    if [[ $retained ]]; then
        local selector=RoomEntry
        if [[ $family == grouped ]]; then selector=GroupedEntry; fi
        cp "$retained/$family-llvm.txt" "$retained/$family-changed.txt" "$dir/"
        "$llvm" entry-rows "$family" "$target" "$dir/body" "$dir/$family-llvm.txt" \
            "$dir/$family-changed.txt" "$here/$selector.lean.in" >"$dir/observed"
        head -n 1 "$dir/observed" >"$dir/selector"
        tail -n +2 "$dir/observed" >"$dir/$selector.lean"
        "$checks" select-entry "$here" "$out" "$dir" >"$dir/entry"
    else
        set -- "$family" --emit --image "$dir/measure" --output "$dir"
        if [[ $objdump ]]; then set -- "$@" --objdump "$objdump"; fi
        MACHO_IMAGE=$image MAKOTO_LLVM_BATCH=$llvm sh "$here/entry.sh" "$@" >"$dir/entry"
    fi
    cp "$dir/$family-llvm.txt" "$dir/$family-changed.txt" "$out/"
}

selection_driver() {
    local family=$1 title=$2 previous=$3 dir=$work/$1
    "$checks" "select-prepare-$family" "$here" "$archive" "$dir"
    "$rows" typed-headroom "$family" "$dir/$family-core" "$here/delta_rows/program.json" \
        "$here/delta_rows/headroom.json" "$here/delta_rows/payment.json" >"$dir/sites"
    "$rows" related-controls "$family" "$dir/$family-core" "$dir/$previous-core" \
        "$here/${title}Core.lean.in" >"$dir/related"
    "$walk" "emit-$family" "$dir/body" "$here/${title}Iteration.lean.in" >"$dir/${title}Iteration"
    batch_driver "$dir"
    "$checks" "select-$family" "$here" "$out" "$dir" >"$dir/meta"
    "$schedule" driver "$dir/timed" "$dir/start" "$here/Wrapper.lean.in" "$dir/guard" \
        "$dir/harness" "$out/Wrapper.lean" "$out/Timed.lean" >"$dir/bound"
}

selection_sources() {
    local family=$1 title=$2 previous=$3 parent=$4 dir=$work/$1
    "$transitions" project "$family" "$catalog" "$archive/$family-run/package" \
        "$work/expected-$family" "$archive/$parent/package" >"$dir/projection"
    selection_parts "$dir" "$archive/$family-run/measure"
    cmp "$dir/body" "$dir/linked"
    if [[ $family == grouped ]]; then
        selection_spans "$dir" "$here"
    else
        "$adapter" project "$start" "$target" "$dir/bridge" >"$dir/adapter"
    fi
    selection_entry "$family" "$dir"
    selection_driver "$family" "$title" "$previous"
}

selection_suite() {
    local family=$1 tools=$2 run dir
    batch_suite payment "$archive" "$tools" "$work/prefix" "$out"
    cp "$work/prefix/prior" "$work/prior"
    "$baseline" inputs "$archive/room-run" "$tools" 1635 "$work/prefix/recipe" >"$work/room/input-manifest"
    benchmark mixes "$archive/room-run" --room --check-inputs >"$work/room/linked"
    benchmark room "$archive/run" "$work/expected-room"
    selection_sources room Room payment pay-run
    if [[ $family == grouped ]]; then
        "$baseline" inputs "$archive/grouped-run" "$tools" 1633 "$work/prefix/recipe" >"$work/grouped/input-manifest"
        benchmark mixes "$archive/grouped-run" --grouped --check-inputs >"$work/grouped/linked"
        benchmark grouped "$archive/run" "$work/expected-grouped"
        selection_sources grouped Grouped room room-run
        for run in run carry pay-run room-run; do
            dir=$work/span-$run
            mkdir "$dir"
            selection_parts "$dir" "$archive/$run/measure"
            selection_spans "$dir" "$out"
            cmp "$dir/spans" "$work/grouped/spans"
        done
    fi
}

selection_adapter() {
    local dir=$work/grouped
    mkdir "$dir/baseline"
    selection_parts "$dir/baseline" "$archive/run/measure"
    "$walk" emit-baseline "$dir/baseline/body" "$here/Linked.lean.in" >"$dir/Linked"
    "$adapter" wrapper "$start" "$target" "$dir/baseline/bridge" "$here/Wrapper.lean.in" >"$dir/Wrapper"
    selection_parts "$dir" "$archive/grouped-run/measure"
    selection_entry grouped "$dir"
    "$adapter" call-entry "$start" "$target" "$dir/bridge" "$dir/measure" "$dir/entry" \
        "$here/AdapterCall.lean.in" >"$dir/AdapterCall"
    "$checks" select-call "$here" "$out" "$dir" >"$dir/meta"
}
