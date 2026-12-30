#!/bin/sh
# Fresh selector, row or full residual proofs. Retained code is data.
set -eu
usage() {
    echo 'usage: residual_verify.sh --machine DIR --lean-bin DIR [--output DIR] [--archive DIR] [--image FILE] [--batch-only | --selector-only [--mutations]] [--leading | --collected]'
}
invalid() { usage >&2; exit 2; }
machine='' tools='' output='' archive='' image='' kind=projection build=residual mutations=0
while test "$#" -gt 0; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --selector-only|--batch-only)
            test "$kind" = projection || invalid
            if test "$1" = --selector-only; then kind=selector; else kind="batch"; fi
            shift; continue ;;
        --leading|--collected)
            test "$build" = residual || invalid
            build=${1#--}; shift; continue ;;
        --mutations) mutations=1; shift; continue ;;
        --machine|--lean-bin|--output|--archive|--image)
            test "$#" -gt 1 || invalid
            flag=$1 value=$2; shift 2 ;;
        --machine=*|--lean-bin=*|--output=*|--archive=*|--image=*)
            flag=${1%%=*} value=${1#*=}; shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in
        --machine) machine=$value ;;
        --lean-bin) tools=$value ;;
        --output) output=$value ;;
        --archive) archive=$value ;;
        --image) image=$value ;;
    esac
done
test -n "$tools" && test -n "$machine" || invalid
if test "$kind" = selector; then
    test -z "$archive$image" && test "$build" = residual || invalid
else
    test -n "$archive" && test -n "$output" && test "$mutations" = 0 || invalid
    if test "$kind" = batch; then
        test -z "$image" && test "$build" = residual || invalid
    else
        test -n "$image" || invalid
        mutations=1
    fi
fi
test -x "$tools/lean" && test -x "$tools/leanchecker" || invalid
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
if test -z "$output"; then output=$work/proof; fi
if test -e "$output" || test -L "$output"; then echo 'use a fresh output directory' >&2; exit 1; fi

tool() {
    src=$here/$1
    if test "$1" = image; then src=$here/../image; fi
    mkdir "$work/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
native=${MAKOTO_PROJECTION:-$(tool projection)}
adaptive=${MAKOTO_ADAPTIVE_CHECKS:-$(tool adaptive_checks)}
host=${PYTHON:-python3}
template=$here/adaptive_checks/AdaptiveSelectorRelease.lean.in
artifact=package/target/release/niue_fee_reconciliation
ADAPTIVE_RELEASE=${ADAPTIVE_RELEASE:-$(tool adaptive_release)}
export ADAPTIVE_RELEASE
observe() { PYTHON="$host" bash "$here/adaptive_rows.sh" "$machine" "$@"; }

# Reconstruct every unsimplified selector graph with the independent CPU.
sample() {
    variant=$1
    prefix=$work/$variant
    "$reader" code "$2" "$work/key" >"$prefix.code"
    "$native" proof-body "$1" "$prefix.code" "$here/timed_closure/caller-links.json" >"$prefix.body"
    "$adaptive" selector-layout "$prefix.body" >"$prefix.layout"
    set -- --sample "$1" --body "$prefix.body" --layout "$prefix.layout"
    check=selector-release
    if test "$mutations" = 1; then set -- "$@" --mutations; check=selector-proof; fi
    observe "$@" >"$prefix.observed"
    "$native" proof-function "$machine/$variant/$artifact" "$prefix.observed" >"$prefix.fn"
    "$native" proof-graph "$prefix.observed" >"$prefix.graph"
    "$adaptive" "$check" "$prefix.fn" "$prefix.graph" "$template" >"$prefix.proof"
}
run_lean() (
    cd "$output"
    export LEAN_PATH="$output" PATH="$tools:$PATH"
    "$tools/lean" --version >"$work/version"
    while read -r module; do
        echo "Checking $module.lean" >&2
        {
            "$tools/lean" -j1 -s65536 -o "$module.olean" "$module.lean" </dev/null
            "$tools/leanchecker" "$module" </dev/null
        } >"$module.log" 2>&1
    done <"$work/names"
)
compile() {
    "$native" proof-plan "$here" "$1" >"$work/plan"
    "$native" proof-sources "$work" "$1" "$build" "$here" >"$work/sources"
    "$native" proof-stage "$work/sources" "$output" >"$work/names"
    run_lean
    "$native" proof-check "$work/sources" "$work/plan" "$output" >"$work/checks"
}

if test "$kind" != batch; then
    reader=${MAKOTO_IMAGE_READER:-$(tool image)}
    printf '%s' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/key"
    if test "$kind" = selector; then
        mkdir "$output"
        sample adaptive "$machine/../niuepay-range-checks/faster-chain/measure"
        sample valid-first "$machine/../niuepay-valid-first/first/chain/measure"
        sample payment-first "$machine/../niuepay-payment-first/chain/measure"
        sample residual "$machine/../niuepay-residual/chain/measure"
        compile selector
        "$native" proof-selectors "$work" "$mutations" >"$work/report"
        cp "$work/report" "$output/selector.json"
        cat "$work/report"
        exit 0
    fi
    sample "$build" "$image"
    "$native" coverage "$work/$build.body" "$here/projection/blocks.json" >"$work/coverage"
    "$native" project "$work/$build.body" "$here/projection/blocks.json" >"$work/generated"
fi

rows=${MAKOTO_DELTA_ROWS:-$(tool delta_rows)}
series=${MAKOTO_PROOF_SERIES:-$(tool proof_series)}
"$native" proof-delta "$archive/delta-run/$artifact" >"$work/delta"
set -- payment-first residual
if test "$build" != residual; then set -- "$@" "$build"; fi
observe --rows "$@" >"$work/rows"
for variant in adaptive valid-first "$@"; do
    order=residual
    case "$variant" in leading|collected) order=$variant ;; esac
    "$native" proof-core "$machine/$variant/$artifact" "$work/rows" "$variant" >"$work/$variant.core"
    "$rows" adaptive "$order" "$work/$variant.core" "$work/delta" "$here/delta_rows/program.json" \
        "$here/delta_rows/changes.json" "$here/delta_rows/variants.json" >"$work/$variant.batch"
    "$rows" adaptive-terms "$work/$variant.core" >"$work/$variant.terms"
done
"$native" proof-records "$work" >"$work/records"
"$adaptive" selector-batch "$build" "$work/records" >"$work/identity"
"$native" proof-terms "$work/identity" >"$work/terms"
"$rows" adaptive-module "$work/terms" "$here/AdaptiveBatchRows.lean.in" "$here/DeltaRow.lean.in" >"$work/AdaptiveBatchRows.lean"

MAKOTO_DELTA_ROWS="$rows" MAKOTO_PROOF_SERIES="$series" PYTHON="$host" \
    sh "$here/delta_verify.sh" --induction --archive "$archive" --output "$output" --lean-bin "$tools" >&2
compile batch
"$native" proof-metadata "$work" "$output" >"$work/meta"
"$series" derive batch "$here/proof_series/derivations.json" "$work/sources" "$work/meta" "$output" >"$work/result"
"$native" proof-batch "$work/result" >"$work/report"
cp "$work/report" "$output/adaptive-batch.json"
if test "$kind" = batch; then
    "$native" proof-summary "$work/result" "$output" batch
else
    compile projection
    "$native" proof-project "$work" "$build" "$output" >"$work/report"
    cp "$work/report" "$output/residual.json"
    "$native" proof-summary "$work/report" "$output" projection
fi
