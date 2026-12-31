#!/usr/bin/env bash
# Only local readers, compilers, and freshly generated proof sources run.
# Treat each saved image and standalone solver certificate as data.
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"
usage() {
    echo 'usage: payment_verify.sh --machine DIR --study DIR --previous DIR --candidate DIR'
    echo '       --delta-archive DIR --tools DIR --lean-bin DIR [--solver-timeout SECONDS]'
    echo '       [--residual [--payment-first DIR] | --leading DIR | --collected DIR]'
    echo '       [--direct NEW] [--repeat-archive DIR] [--require-faster]'
}
invalid() { usage >&2; exit 2; }
machine='' study='' previous='' candidate='' delta='' tools='' lean=''
variant=payment-first other='' direct='' peer='' gate='' timeout=60
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --require-faster) gate=yes; shift; continue ;;
        --residual) [[ $variant == payment-first ]] || invalid; variant=residual; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || invalid
    value=$2
    [[ $value == /* ]] || value=$PWD/$value
    case $1 in
        --machine) machine=$value ;;
        --study) study=$value ;;
        --previous) previous=$value ;;
        --candidate) candidate=$value ;;
        --delta-archive) delta=$value ;;
        --tools) tools=$value ;;
        --lean-bin) lean=$value ;;
        --solver-timeout)
            [[ $2 =~ ^[+-]?[0-9]+$ ]] || invalid
            [[ $2 =~ ^[+]?0*([1-9][0-9]{0,3})$ ]] || exit 1
            timeout=${BASH_REMATCH[1]}
            (( timeout <= 3600 )) || exit 1 ;;
        --leading|--collected)
            [[ $variant == payment-first && ! $other ]] || invalid
            variant=${1#--} other=$value ;;
        --payment-first)
            [[ ! $other ]] || invalid
            other=$value ;;
        --direct) direct=$value ;;
        --repeat-archive) peer=$value ;;
        *) invalid ;;
    esac
    shift 2
done
[[ $machine && $study && $previous && $candidate && $delta && $tools && $lean ]] || invalid
[[ $variant != payment-first || ! $other$direct ]] || invalid

count_init
for tool in kamotsu makotoc; do
    [[ -f $tools/$tool && ! -L $tools/$tool ]] || exit 1
done
freeze_tools
links=${PAYMENT_LINKS:-$(build_reader payment_links)}
archive_reader=${ADAPTIVE_RELEASE:-$(build_reader adaptive_release)}
export PYTHON="$python" CLOSURE_CHECKS="$checks"
export BATCH_RELEASE=${BATCH_RELEASE:-$(build_reader batch_release)}
export MACHO_IMAGE=${MACHO_IMAGE:-$(build_reader image)}
export TIMED_CLOSURE=${TIMED_CLOSURE:-$(build_reader timed_closure)}
export BATCH_ADAPTER=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
run() { reply "$links" "study-$1" "$variant" "$work"; }
observe() { ADAPTIVE_RELEASE="$archive_reader" reply bash "$here/adaptive_rows.sh" "$machine" "$@"; }
clocks() { reply benchmark payment_first --observations "$@"; }
cp "$here/payment_links/study.json" "$work/study.json"
run tools >"$work/prior"
read -r prior <"$work/prior"
repeat=false compare=false linked=false
if [[ $peer ]]; then repeat=true; fi
if [[ $other ]]; then compare=true; fi
if [[ $direct ]]; then linked=true; fi
printf '{"repeat":%s,"compare":%s,"direct":%s}' "$repeat" "$compare" "$linked" >"$work/options"
clocks archive valid-first "$previous" >"$work/previous"
observe --accepted "$variant" >"$work/release"
if [[ $peer ]]; then
    clocks paired "$variant" "$candidate" "$work/previous" "$peer" >"$work/observed"
else
    clocks archive "$variant" "$candidate" "$work/previous" >"$work/observed"
fi
if [[ $prior != valid-first ]]; then observe --accepted "$prior" >"$work/parent"; fi
src=package/target/release/niue_fee_reconciliation
reply "$archive_reader" goals "$machine/$prior/$src.ofuda" "$machine/$variant/$src.ofuda" >"$work/goals"

# Work exclusively from the private image snapshots. The independent
# benchmark also checks the complete measured inputs before comparison.
echo '["*_4main6corpus10ref_record","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/keys"
echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/wrapper"
snapshot() {
    reply "$TIMED_CLOSURE" caller-file "$1/measure" >"$2.measure"
    reply "$MACHO_IMAGE" code "$2.measure" "$work/keys" >"$2.code"
}
for kind in chain slices; do
    folder=$work/$kind
    mkdir "$folder"
    snapshot "$previous/$kind" "$folder/previous"
    snapshot "$candidate/$kind" "$folder/current"
    if [[ $peer ]]; then
        reply "$MACHO_IMAGE" relink "$folder/current.measure" "$peer/$kind/measure" "$work/wrapper" >"$folder/repeat"
    fi
    if [[ $other ]]; then
        snapshot "$other/$kind" "$folder/other"
        clocks image "$prior" "$other/$kind" >"$folder/other.pin"
        clocks image "$variant" "$candidate/$kind" >"$folder/current.pin"
        for side in current other; do
            reply "$MACHO_IMAGE" index "$folder/$side.measure" >"$folder/$side.index"
        done
    fi
done
run body >"$work/body"

# The native packet reader binds the selected wrapper to its unique
# call, panic handler, frame and pinned 989-instruction body.
packet() {
    local key=$1 file=$2 start target
    reply "$MACHO_IMAGE" index "$file" >"$work/index"
    reply "$TIMED_CLOSURE" caller-select "$file" "$work/index" >"$work/select"
    reply "$MACHO_IMAGE" code "$file" "$work/select" >"$work/code"
    reply "$TIMED_CLOSURE" caller-extract "$file" "$work/code" "$work/$key.pin" >"$work/$key.packet"
    if [[ $key == base ]]; then return; fi
    reply "$TIMED_CLOSURE" caller-bridge "$work/$key.packet" >"$work/bridge"
    reply "$TIMED_CLOSURE" caller-addresses "$work/$key.packet" >"$work/addresses"
    read -r start target <"$work/addresses"
    reply "$BATCH_ADAPTER" project "$start" "$target" "$work/bridge" >"$work/$key.project"
    reply "$BATCH_ADAPTER" controls "$start" "$target" "$work/bridge" >"$work/edits"
    {
        printf '['; cat "$work/$key.packet"; printf ','; cat "$work/base.packet"
        printf ','; cat "$work/edits"; printf ']'
    } >"$work/control"
    reply "$TIMED_CLOSURE" caller-controls "$work/control" >"$work/$key.controls"
}
reply "$TIMED_CLOSURE" caller-fixture "$here/timed_closure/caller-links.json" 0 >"$work/base.pin"
reply "$TIMED_CLOSURE" caller-file "$study/base/measure" >"$work/base.measure"
packet base "$work/base.measure"
for side in previous current; do
    run "$side" >"$work/$side.pin"
    packet "$side" "$work/chain/$side.measure"
done
{
    printf '['; cat "$work/current.packet"; printf ','; cat "$work/previous.packet"; printf ']'
} >"$work/group"
reply "$TIMED_CLOSURE" caller-source "$work/group" "$here" >"$work/AdaptiveCaller.lean"
reply sh "$here/timed_closure/replay.sh" "$work/AdaptiveCaller.lean" "$lean" "$TIMED_CLOSURE" 0 >"$work/lean"

root=$machine/$variant
reply bash "$here/adaptive_replay.sh" source "$root" "$tools" >"$work/replay"
reply bash "$here/batch_paths.sh" --observations "$work/body" --timeout "$timeout" \
    --mutations --lrat "$root/lrat" >"$work/symbolic"
observe --row "$variant" --mutations >"$work/core_row"
if [[ $direct ]]; then
    extra=()
    if [[ $variant != residual ]]; then extra=("--$variant"); fi
    MAKOTO_IMAGE_READER="$MACHO_IMAGE" sh "$here/linked_verify.sh" --machine "$machine" --archive "$delta" \
        --image "$work/chain/current.measure" --output "$direct" --lean-bin "$lean" ${extra[@]+"${extra[@]}"} >&2
    cp "$direct/linked.json" "$work/induction"
else
    sh "$here/delta_verify.sh" --archive "$delta" --output "$work/proof" --lean-bin "$lean" --induction >&2
    cp "$work/proof/adaptive-induction.json" "$work/induction"
fi
run delta >"$work/identity"
read -r identity <"$work/identity"
reply "$archive_reader" shared "$delta/delta-run/$src" "$root/$src" "$identity" >"$work/shared_core"
for kind in slices chain; do
    # The benchmark checks the private copy against its pinned sources, C
    # object and image before that copy is used.
    input=$work/inputs/$kind
    mkdir -p "$input"
    cp "$candidate/$kind/"{main.rs,selfcheck.rs,oracles.rs,timing.rs,kernel.c,kernel.o,measure} "$input/"
    clocks image "$variant" "$input" >"$work/$kind/input.pin"
    caller_record "$input" >"$work/$kind/record"
    reply bash "$here/adaptive_replay.sh" image "$input" "$work/$kind/record" >"$work/$kind/image"
done
run report >"$work/report"
if [[ $gate ]]; then reply "$links" faster "$work/report" >"$work/gate"; fi
cat "$work/report"
if [[ $gate ]]; then [[ $(cat "$work/gate") == true ]] || exit 2; fi
