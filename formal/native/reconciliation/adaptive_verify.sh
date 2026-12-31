#!/usr/bin/env bash
# Run the native adaptive and valid-first study. Saved executables are
# always data. Only --tools opts in to the local source and C object replay.
# The archived Rust callers are never linked again.
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"
usage() {
    echo 'usage: adaptive_verify.sh --machine DIR --study DIR --candidate DIR [--repeat-archive DIR]'
    echo '       [--tools DIR] [--lean-bin DIR [--delta-archive DIR]] [--mutations] [--replay-lrat] [--require-faster]'
}
invalid() { usage >&2; exit 2; }
machine='' study='' candidate='' peer='' tools='' lean='' delta='' gate=''
changes=false lrat=false replay=false induction=false
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --mutations) changes=true; shift; continue ;;
        --replay-lrat) lrat=true; shift; continue ;;
        --require-faster) gate=yes; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || invalid
    value=$2
    [[ $value == /* ]] || value=$PWD/$value
    case $1 in
        --machine) machine=$value ;;
        --study) study=$value ;;
        --candidate) candidate=$value ;;
        --repeat-archive) peer=$value ;;
        --tools) tools=$value ;;
        --lean-bin) lean=$value ;;
        --delta-archive) delta=$value ;;
        *) invalid ;;
    esac
    shift 2
done
[[ $machine && $study && $candidate ]] || invalid
[[ ! $delta || $lean ]] || invalid
reservation_init
python=${PYTHON:-python3.12}
export PYTHON="$python"
bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
reader=${ADAPTIVE_RELEASE:-$(build_reader adaptive_release)}
export ADAPTIVE_RELEASE="$reader"
cp "$here/adaptive_release/pins.json" "$work/pins.json"
run() { reply "$reader" "study-$1" "$work" "${2:--}" "${3:--}"; }
if [[ $tools ]]; then
    replay=true
    for tool in kamotsu makotoc; do
        [[ -f $tools/$tool && ! -L $tools/$tool ]] || exit 1
    done
    freeze_tools
    cp "$here/payment_links/study.json" "$work/study.json"
    run tools >"$work/tools.answer"
    [[ $(cat "$work/tools.answer") == true ]] || exit 1
    export BATCH_RELEASE=${BATCH_RELEASE:-$(build_reader batch_release)}
    export CLOSURE_CHECKS=${CLOSURE_CHECKS:-$(build_reader closure_checks)}
fi
if [[ $delta ]]; then induction=true; fi
printf '{"mutations":%s,"lrat":%s,"replay":%s,"delta":%s}' \
    "$changes" "$lrat" "$replay" "$induction" >"$work/options"
export MACHO_IMAGE=${MACHO_IMAGE:-$(build_reader image)}
export TIMED_CLOSURE=${TIMED_CLOSURE:-$(build_reader timed_closure)}
export BATCH_ADAPTER=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
set -- "$study" --candidate "$candidate/first/chain"
if [[ $lean ]]; then set -- "$@" --lean-bin "$lean"; fi
if [[ $changes == true ]]; then set -- "$@" --mutations; fi
reply sh "$here/adaptive_caller.sh" "$@" >"$work/caller"
set -- --replay "$candidate"
if [[ $peer ]]; then set -- "$@" --repeat-archive "$peer"; fi
reply benchmark valid_first_checks "$@" >"$work/timing"

artifact=package/target/release/niue_fee_reconciliation
echo '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/key"
for build in adaptive valid-first; do
    root=$machine/$build
    stage=$work/$build
    mkdir "$stage"
    run pins "$build" >"$stage/pins"
    reply "$reader" release "$root" "$stage/pins" >"$stage/release"
    for kind in slices chain; do
        dir=$candidate/first/$kind
        if [[ $build == adaptive ]]; then dir=$study/faster-$kind; fi
        run "$kind" "$build" "$dir" >"$stage/$kind"
        reply "$TIMED_CLOSURE" caller-file "$dir/measure" >"$stage/$kind.measure"
        reply "$MACHO_IMAGE" code "$stage/$kind.measure" "$work/key" >"$stage/$kind.code"
        if [[ $tools ]]; then
            # Recheck the complete private inputs before using them.
            input=$stage/$kind.inputs
            mkdir "$input"
            cp "$dir/"{main.rs,selfcheck.rs,oracles.rs,timing.rs,kernel.c,kernel.o} "$input/"
            cp "$stage/$kind.measure" "$input/measure"
            run "$kind" "$build" "$input" >"$stage/recheck"
            cmp "$stage/$kind" "$stage/recheck" >&2
            caller_record "$input" >"$stage/$kind.record"
            reply bash "$here/adaptive_replay.sh" image "$input" "$stage/$kind.record" >"$stage/$kind.image"
        fi
    done
    if [[ $tools ]]; then
        reply bash "$here/adaptive_replay.sh" source "$root" "$tools" >"$stage/replay"
    fi
    run body "$build" >"$stage/body"
    set -- --observations "$stage/body"
    if [[ $changes == true ]]; then set -- "$@" --mutations; fi
    if [[ $lrat == true ]]; then set -- "$@" --lrat "$root/lrat"; fi
    reply bash "$here/batch_paths.sh" "$@" >"$stage/symbolic"
done
reply "$reader" goals "$machine/adaptive/$artifact.ofuda" "$machine/valid-first/$artifact.ofuda" >"$work/goal_changes"
if [[ $lrat == true ]]; then
    set -- --certify default --replay "$machine/core-rows"
    if [[ $changes == true ]]; then set -- "$@" --mutations; fi
    reply bash "$here/adaptive_rows.sh" "$machine" "$@" >"$work/rows"
fi
if [[ $delta ]]; then
    sh "$here/delta_verify.sh" --archive "$delta" --output "$work/proof" --lean-bin "$lean" --induction >&2
    cp "$work/proof/adaptive-induction.json" "$work/induction"
    run delta >"$work/identity"
    read -r identity <"$work/identity"
    for build in adaptive valid-first; do
        reply "$reader" shared "$delta/delta-run/$artifact" "$machine/$build/$artifact" "$identity" >"$work/$build/shared"
    done
    cmp "$work/adaptive/shared" "$work/valid-first/shared" >&2
    cp "$work/adaptive/shared" "$work/shared_core"
fi
run report >"$work/report"
if [[ $gate ]]; then run gate >"$work/gate"; fi
cat "$work/report"
if [[ $gate ]]; then [[ $(cat "$work/gate") == true ]] || exit 2; fi
