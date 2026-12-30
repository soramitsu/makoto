#!/usr/bin/env bash
# Compile only freshly projected sources. The archived proof supplies
# hashes used to compare the independent rebuild.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"
source "$(dirname "$0")/proof_extension.sh"

usage() {
    echo 'usage: bash stack_verify.sh --archive DIR --output DIR --lean-bin DIR [--jobs 1..16] [--objdump FILE]'
}
bad() { usage >&2; exit 2; }
archive='' output='' lean_bin='' objdump='' jobs=2
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --archive) archive=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean_bin=$2 ;;
        --objdump) objdump=$2 ;;
        --jobs) jobs=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $output && $lean_bin && ( $jobs == [1-9] || $jobs == 1[0-6] ) ]] || bad
[[ $archive ]] || bad
if [[ -e $output || -L $output ]]; then echo 'use a fresh output directory' >&2; exit 2; fi
lean_bin=$(cd "$lean_bin" && pwd -P)
reservation_init
proof_init
archive=$(cd "$archive" && pwd -P)
batch=$archive/arm/validation
MAKOTO_DELTA_ROWS=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
MAKOTO_PROOF_SERIES=$PROOF_SERIES
export MAKOTO_DELTA_ROWS MAKOTO_PROOF_SERIES
sh "$here/delta_verify.sh" --archive "$batch" --output "$output" --lean-bin "$lean_bin" >&2
output=$(cd "$output" && pwd -P)

MACHO_IMAGE=${MACHO_IMAGE:-$(build_reader image)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(build_reader timed_closure)}
BATCH_ADAPTER=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
MAKOTO_DEFERRED_CHECKS=${MAKOTO_DEFERRED_CHECKS:-$(build_reader deferred_checks)}
export MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER MAKOTO_DEFERRED_CHECKS
set -- --emit --archive "$batch" --output "$work/deferred"
if [[ $objdump ]]; then set -- "$@" --objdump "$objdump"; fi
sh "$here/deferred_verify.sh" "$@"
sh "$here/deferred_verify.sh" --emit --caller --archive "$archive/arm" --output "$work/caller"
cp "$work/deferred/listing" "$output/deferred-llvm.txt"

STACK_CHECKS=${STACK_CHECKS:-$(build_reader stack_checks)}
"$STACK_CHECKS" proof-graph "$here" "$work" >"$work/graph"
plan=$work/catalog
proof_compile stack "$output" "$work/graph" "$work/layers" "$work/ordinary"

derive() {
    local dir=$work/$1
    "$lean_bin/lean" --version >"$dir/version"
    "$MAKOTO_DEFERRED_CHECKS" "$2" "$dir" "$output" >"$dir/meta"
    "$PROOF_SERIES" derive "$1" "$here/proof_series/derivations.json" "$dir/sources" \
        "$dir/meta" "$output" >"$dir/report"
    "$MAKOTO_DELTA_ROWS" delta-report "$dir/report" >"$dir/pretty"
    cp "$dir/pretty" "$output/$1-report.json"
}
derive deferred audit-meta
derive caller audit-caller-meta
"$STACK_CHECKS" proof-report "$here" "$archive/proof" "$output" "$work/stack" \
    "$work/deferred/body" "$work/deferred/ops" >"$work/report"
"$MAKOTO_DELTA_ROWS" delta-report "$work/report" >"$work/pretty"
cp "$work/pretty" "$output/stack-report.json"
"$STACK_CHECKS" proof-summary "$work/report"
