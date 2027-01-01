#!/usr/bin/env bash
# Shared observers for the capacity and grouped archive studies. Every
# candidate edit is made on a private copy and checked before restoration.
# shellcheck source=count_sources.sh
source "$(dirname "${BASH_SOURCE[0]}")/count_sources.sh"

archive_init() {
    count_init
    : "${tools:=}" "${previous:=}" "${run:=}" "${goals:=}" "${modules:=}"
    image=${MACHO_IMAGE:-$(build_reader image)}
    mutations=${ARCHIVE_MUTATIONS:-$(build_reader archive_mutations)}
    export MACHO_IMAGE=$image
}

archive_readers() {
    transitions=${GOAL_TRANSITIONS:-$(build_reader goal_transitions)}
    baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
    benchmark mixes --recipe >"$work/recipe"
}

reader() { "$checks" "$family-$1" "$here" "$archive" "$work"; }
# Bind the frozen build recipe, receipts, witnesses and unchanged Rust
# inputs, then ask the independent benchmark reader for the linked bytes.
input_release() {
    local folder=$1 total=$2 flag=$3
    "$baseline" inputs "$folder" "$tools" "$total" "$work/recipe" >"$work/$flag-manifest"
    benchmark mixes "$folder" "--$flag" --check-inputs >"$work/$flag-linked"
}

project() {
    "$transitions" project "$family" "$catalog" "$package" "$work/expected" "$previous/package"
}

prepare_copy() {
    private_copy "$run" "$work/current"
    current=$work/current
    package=$current/package
    receipt=package/target/release/niue_fee_reconciliation.ofuda
    input_release "$current" "$goals" "$family"
    mv "$work/$family-linked" "$work/linked"
    benchmark mixes "$current" "--$family" --fixture >"$work/observed"
    benchmark "$family" "$base" "$work/expected"
    project >"$work/projection"
}

# Observe both selected functions in exactly the bytes used above.
study_image() {
    local method=$1
    adapter=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
    cp "$current/measure" "$work/measure"
    "$image" index "$work/measure" >"$work/index"
    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
    "$image" code "$work/measure" "$work/selectors" >"$work/code"
    "$checks" select-parts "$here" "$archive" "$work" >"$work/addresses"
    read -r start target <"$work/addresses"
    cmp "$work/body" "$work/linked"
    "$adapter" "$method" "$start" "$target" "$work/bridge" >"$work/adapter"
}

prepare_study() {
    local stack prior
    stack=${STACK_CHECKS:-$(build_reader stack_checks)}
    "$stack" archive-identity "$archive" >"$work/identity"
    if [[ $family == room ]]; then reader identity; else study identity; fi
    reader releases
    input_release "$base" 844 rebuilt
    input_release "$archive/carry" 839 carry
    input_release "$archive/pay-run" 1162 pay
    if [[ $family == grouped ]]; then input_release "$previous" 1635 room; fi
    prepare_copy
    benchmark "$family" "$base" "$work/package" --mutants "$archive/mutants.py"
    # This reader also reprojects the predecessor packages and compares
    # every retained Lean dependency and both listings for each selector.
    prior=$(CLOSURE_CHECKS=$checks GOAL_TRANSITIONS=$transitions bash "$here/selector_retained.sh" "$family" "$archive")
    [[ $prior == "$modules" ]]
}

witness_name() {
    local LC_ALL=C
    set -- "$current/${receipt%.ofuda}.evidence/"*
    [[ -f $1 && ${1##*/} =~ ^[0-9a-f]{64}$ ]] || { echo 'expected one witness named by its digest' >&2; exit 1; }
    witness=${1#"$current/"}
}

reindex() {
    local root=$1 name=$2 data=$3
    if cmp -s "$root/$name" "$data"; then echo "no-op control $name" >&2; exit 1; fi
    "$mutations" rehash "$root/manifest.json" "$data" "$name" >"$work/new-manifest"
    if cmp -s "$root/manifest.json" "$work/new-manifest"; then echo 'no-op manifest control' >&2; exit 1; fi
    mv "$root/manifest.json" "$work/saved-manifest"
    mv "$root/$name" "$work/saved"
    mv "$work/new-manifest" "$root/manifest.json"
    mv "$data" "$root/$name"
}

restore() {
    mv "$work/saved-manifest" "$1/manifest.json"
    mv "$work/saved" "$1/$2"
}

rehashed_controls() {
    local root=$1 flag=$2 key part label reason
    "$checks" "$flag-rehash" "$here" "$archive" "$work" >"$work/machine-plan"
    while IFS=$'\t' read -r key part label reason; do
        case $part in
            kernel.c|kernel.o|measure|selfcheck.rs) ;;
            *) [[ $flag == grouped && $part == "$witness" ]] || exit 1 ;;
        esac
        reindex "$root" "$part" "$work/$key"
        if [[ $flag == grouped && $part == "$witness" ]]; then
            reject "$label" "$reason" "$baseline" inputs "$root" "$tools" "$goals" "$work/recipe"
        else
            reject "$label" "$reason" benchmark mixes "$root" "--$flag" --check-inputs
            if [[ $flag == room && $part == selfcheck.rs ]]; then
                reject 'original Rust reference' 'different Rust reference' \
                    benchmark mixes "$root" --room --headroom --check-inputs
            fi
        fi
        restore "$root" "$part"
    done <"$work/machine-plan"
}
