#!/usr/bin/env bash
# Isolation for the baseline readers. Only trusted checkers and tools
# execute, even for a snapshot with an internally consistent manifest.

baseline_source() {
    : "${baseline:?}" "${here:?}"
    "$baseline" source "$1" "$here/baseline_checks/syntax.json" "$tree" "$core"
}

# Success requires a changed input and the specific refusal from the
# independent reader. Restore the pristine input before the next edit.
one_edit() {
    local path=$1 payload=$2 label=$3 why=$4
    shift 4
    if cmp -s "$path" "$payload"; then echo "empty edit $label" >&2; exit 1; fi
    mv "$path" "$work/saved"
    cp "$payload" "$path"
    reject "$label" "$why" "$@"
    mv "$work/saved" "$path"
}

source_controls() {
    local input=$1 package kernel tree core goal
    local work=$2
    mkdir "$work"
    "$baseline" proof-pins "$here" "$work" "$work" >"$work/pins"
    read -r tree core <"$work/pins"
    baseline_source "$input" >"$work/checked"
    package=$work/package
    kernel=$package/target/release/niue_fee_reconciliation
    mkdir -p "$package/src" "$package/target/release"
    cp "$input/Kamotsu.toml" "$package/"
    cp "$input/src/"{reconciliation,reconciliation.proof,reconciliation.spec}.mkt "$package/src/"
    cp "$input/target/release/"niue_fee_reconciliation{,.ofuda} "$package/target/release/"
    baseline_source "$package" >"$work/snapshot"
    cmp "$work/checked" "$work/snapshot" >&2
    "$baseline" syntax-controls "$kernel" "$here/baseline_checks/syntax.json" >"$work/syntax"
    "$baseline" release "$package/src/reconciliation.mkt" "$package/src/reconciliation.spec.mkt" \
        "$kernel" "$kernel.ofuda" >"$work/changes"
    "$baseline" archive-release "$package" "$work" >"$work/key"
    IFS= read -r goal <"$work/key"
    one_edit "$package/src/reconciliation.mkt" "$work/module" module "source tree" baseline_source "$package"
    one_edit "$package/src/reconciliation.spec.mkt" "$work/spec" spec "source tree" baseline_source "$package"
    one_edit "$kernel.ofuda" "$work/open" open "$goal" baseline_source "$package"
    "$baseline" syntax "$work/artifact" "$here/baseline_checks/syntax.json" >"$work/valid"
    if cmp -s "$kernel" "$work/artifact"; then exit 1; fi
    cp "$work/artifact" "$kernel"
    one_edit "$kernel.ofuda" "$work/ofuda" "contract and matching digests" Core baseline_source "$package"
    "$baseline" archive-source "$package" "$work"
}

verify_copy() { release_inputs "$root" 844; }

reindex() {
    "$baseline" archive-files "$root" "$work" >"$work/table"
    "$mutations" reindex "$manifest" "$work/table" >"$work/updated"
    one_edit "$manifest" "$work/updated" "$1" "${2:-package layout}" verify_copy
}

archive_controls() {
    local root recipe=$work/recipe manifest image mutations
    local key part label reason name stray evidence folder moved other
    image=${MACHO_IMAGE:-$(build_reader image)}
    mutations=${ARCHIVE_MUTATIONS:-$(build_reader archive_mutations)}
    other=$1/measure
    local work=$2
    mkdir "$work"
    cp "$recipe" "$work/recipe"
    root=$work/archive
    manifest=$root/manifest.json
    release_inputs "$1" 844 >"$work/manifest"
    private_copy "$1" "$root"
    verify_copy >"$work/snapshot"
    cmp "$work/manifest" "$work/snapshot" >&2
    "$mutations" manifests "$manifest" >"$work/edits"
    "$baseline" archive-manifests "$root" "$work" >"$work/plan"
    while IFS=$'\t' read -r key part label reason; do
        [[ $part == manifest.json ]] || { echo "the plan changes another file: $part" >&2; exit 1; }
        one_edit "$manifest" "$work/$key" "$label" "$reason" verify_copy
    done <"$work/plan"
    for name in main.rs oracles.rs selfcheck.rs timing.rs; do
        cp "$root/$name" "$work/original"
        printf '\n' >>"$root/$name"
        reindex "$name" "driver changed"
        mv "$work/original" "$root/$name"
    done
    stray=$root/additional.rs
    : >"$stray"
    reject "unlisted file" archive verify_copy
    reindex "additional file"
    rm "$stray"
    ln -s main.rs "$stray"
    reject "indirect path" symlink verify_copy
    rm "$stray"
    mv "$root/kernel.o" "$work/kernel.o"
    reindex "missing object"
    mv "$work/kernel.o" "$root/kernel.o"
    "$baseline" archive-evidence "$root" "$work" >"$work/path"
    read -r evidence <"$work/path"
    folder=${evidence%/*}
    mkdir "$root/$folder/nested"
    for moved in "$folder/$(printf '%064d' 0 | tr 0 z)" "$folder/nested/${evidence##*/}"; do
        mv "$root/$evidence" "$root/$moved"
        reindex "$moved"
        mv "$root/$moved" "$root/$evidence"
    done
    rmdir "$root/$folder/nested"
    verify_copy >"$work/unchanged"
    cmp "$work/manifest" "$work/unchanged" >&2
    mv "$work/rejected" "$work/files"

    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
    "$image" relink "$root/measure" "$other" "$work/selectors" >"$work/link"
    "$image" index "$root/measure" >"$work/index"
    "$baseline" archive-layout "$root" "$work" >"$work/layout"
    "$mutations" images "$root/measure" "$work/layout" >"$work/edits"
    "$baseline" archive-images "$root" "$work" >"$work/plan"
    mv "$manifest" "$work/original"
    while IFS=$'\t' read -r key part label reason; do
        [[ $part == measure ]] || { echo "the plan changes another file: $part" >&2; exit 1; }
        if cmp -s "$root/measure" "$work/$key"; then exit 1; fi
        "$mutations" rehash "$work/original" "$work/$key" measure >"$manifest"
        cp "$work/$key" "$root/measure"
        verify_copy >"$work/rehash"
        reject "$label" "$reason" "$image" relink "$root/measure" "$other" "$work/selectors"
        if [[ $label == "wrapper call" ]]; then
            reject "self comparison" "direct wrapper call" "$image" relink "$root/measure" "$root/measure" "$work/selectors"
        fi
        cp "$other" "$root/measure"
    done <"$work/plan"
    mv "$work/rejected" "$work/images"
    "$baseline" archive-controls "$root" "$work"
}

# The Core interpreter and the instruction lifter check their own edit
# plans. A structural failure is useful only with its expected reason.
batch_edits() {
    local dir=$1 i label reason
    : "${rows:?}" "${walk:?}" "${adapter:?}" "${start:?}" "${target:?}"
    printf '[13,6,7]' >"$dir/indices"
    "$baseline" translate "$dir/program" "$dir/indices" >"$dir/translations"
    "$rows" baseline-controls "$dir/program" "$dir/terms" "$dir/translations" >"$dir/core-edits"
    "$baseline" proof-counterexamples "$here" "$dir" "$dir" >"$dir/witnesses"
    "$baseline" examples "$dir/witnesses" "$here/CoreControls.lean.in" >"$dir/examples"
    "$rows" baseline-module "$dir/terms" "$here/CoreRow.lean.in" "$dir/examples" >"$dir/module"
    "$baseline" machine-stage "$dir/body" "$dir" >"$dir/instructions"
    while IFS=$'\t' read -r i label reason; do
        if [[ $reason ]]; then
            reject "$label" "$reason" "$walk" baseline "$dir/edit-$i"
        else
            "$walk" baseline "$dir/edit-$i" >"$dir/tree-$i"
        fi
    done <"$dir/instructions"
    mv "$work/rejected" "$dir/rejected"
    "$baseline" proof-trees "$here" "$dir" "$dir" >"$dir/trees"
    "$baseline" render "$dir/trees" "$here/Controls.lean.in" >"$dir/machine-edits"
    "$adapter" controls "$start" "$target" "$dir/bridge" >"$dir/adapter-edits"
}
