#!/usr/bin/env bash
# Offline replay of retained evidence. Only checkout tools execute here.
# Use deferred_verify.sh to recompile and check the Lean modules afresh.
set -euo pipefail
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() {
    echo 'usage: deferred_archive.sh --archive DIR [--caller [--rebuilt DIR]] [--independent | --controls]'
}
bad() { usage >&2; exit 2; }
archive='' rebuilt='' independent=0 controls=0 caller=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --caller) caller=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --independent) independent=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --archive) archive=$2 ;;
        --rebuilt) rebuilt=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive ]] || bad
if (( controls )); then [[ ! $rebuilt && $independent == 0 ]] || bad; fi
if [[ $rebuilt ]]; then (( caller )) || bad; fi
if (( caller )); then
    previous=$archive/arm stage=caller suffix=-caller
else
    previous=$archive/validation stage=deferred suffix=''
fi
reservation_init
python=${PYTHON:-python3.12}
out=$archive/proof
plan=$here/proof_series/derivations.json
STACK_CHECKS=${STACK_CHECKS:-$(build_reader stack_checks)}
export STACK_CHECKS
if (( ! controls )); then "$STACK_CHECKS" "archive-$stage" "$archive" >"$work/files"; fi
MAKOTO_DEFERRED_CHECKS=${MAKOTO_DEFERRED_CHECKS:-$(build_reader deferred_checks)}
MAKOTO_DELTA_ROWS=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
PROOF_SERIES=${PROOF_SERIES:-${MAKOTO_PROOF_SERIES:-$(build_reader proof_series)}}
MAKOTO_PROOF_SERIES=$PROOF_SERIES
MACHO_IMAGE=${MACHO_IMAGE:-$(build_reader image)}
BATCH_ADAPTER=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(build_reader timed_closure)}
CALLER_CONSISTENCY=${CALLER_CONSISTENCY:-$(build_reader caller_consistency)}
export MAKOTO_DEFERRED_CHECKS MAKOTO_DELTA_ROWS PROOF_SERIES MAKOTO_PROOF_SERIES
export MACHO_IMAGE BATCH_ADAPTER TIMED_CLOSURE CALLER_CONSISTENCY
audit=$MAKOTO_DEFERRED_CHECKS
rows=$MAKOTO_DELTA_ROWS
if (( ! controls )); then
    set -- --archive "$previous"
    if (( independent )); then set -- "$@" --independent; fi
    if (( caller )); then
        bash "$here/deferred_archive.sh" "$@" >"$work/prior"
    else
        "$python" -OB "$here/delta_archive.py" "$@" >"$work/prior"
    fi
fi

set -- --archive "$previous" --output "$work/input" --emit
if (( caller )); then
    MAKOTO_CALLER_CHECKS=${MAKOTO_CALLER_CHECKS:-$(build_reader caller_checks)}
    export MAKOTO_CALLER_CHECKS
    set -- "$@" --caller
else
    [[ -f $out/deferred-llvm.txt && ! -L $out/deferred-llvm.txt ]] || {
        echo 'missing or indirect LLVM listing' >&2
        exit 1
    }
    MAKOTO_LLVM_BATCH=${MAKOTO_LLVM_BATCH:-$(build_reader llvm_batch)}
    export MAKOTO_LLVM_BATCH
    set -- "$@" --listing "$out/deferred-llvm.txt"
fi
sh "$here/deferred_verify.sh" "$@"
"$audit" "audit-offline$suffix" "$work/input" "$out" >"$work/meta"

compare() {
    cmp -s "$1" "$2" || { echo "changed data in $1" >&2; return 1; }
}
inventory() { "$audit" "offline$suffix-inventory" "$work" "$1" "$previous/proof"; }
derive() { "$PROOF_SERIES" derive "$stage" "$plan" "$work/input/sources" "${2:-$work/meta}" "$1"; }
qualify() {
    derive "$1" >"$work/report" || return 1
    "$rows" delta-report "$work/report" >"$work/pretty" || return 1
    compare "$1/$stage-report.json" "$work/pretty"
}

if (( ! controls && ! caller )); then
    "$rows" delta-project "$here" "$previous" >"$work/projected"
    "$rows" delta-sources "$work/projected" >"$work/typed-sources"
    "$rows" delta-metadata "$work/projected" "$work/input/version" "$out/Headroom.log" >"$work/typed-meta"
    "$PROOF_SERIES" derive delta "$plan" "$work/typed-sources" "$work/typed-meta" "$out" >"$work/typed"
    "$rows" delta-report "$work/typed" >"$work/pretty"
    compare "$out/report.json" "$work/pretty"
    compare "$previous/proof/report.json" "$work/pretty"
fi
if (( caller || ! controls )); then inventory "$out" >/dev/null; fi
qualify "$out"
prefix() {
    bash "$here/deferred_timing.sh" --scope chains --previous "$previous" --campaign "$archive/chains" "$@"
}
if (( ! controls )); then
    if (( caller )); then
        prefix >"$work/timing"
        "$CALLER_CONSISTENCY" --archive "$archive" >"$work/common"
        compare "$archive/repeatability.json" "$work/common"
        : >"$work/fresh"
        if [[ $rebuilt ]]; then
            "$STACK_CHECKS" archive-rebuild "$out" "$rebuilt" >"$work/fresh"
        fi
    else
        bash "$here/deferred_timing.sh" --previous "$previous" --campaign "$archive/retest" >"$work/timing"
    fi
    compare "$archive/comparison.json" "$work/timing"
    "$audit" "offline$suffix-summary" "$work"
    exit
fi

# Replay emitted edits through the same readers. Keep all mutations in
# the disposable workspace and check both failure and its diagnostic.
reject() {
    local reason=$1
    shift
    if "$@" >"$work/stdout" 2>"$work/error" || [[ -s $work/stdout ]]; then
        echo "accepted change to $reason" >&2
        exit 1
    fi
    if ! grep -Fq "$reason" "$work/error"; then
        echo "expected rejection for $reason" >&2
        cat "$work/error" >&2
        exit 1
    fi
}
copy=$work/copy
cp -R "$out" "$copy"
"$STACK_CHECKS" archive-rebuild "$out" "$copy" >/dev/null
if (( caller )); then
    clocks=$archive/chains/study/comparisons/delta
    "$MAKOTO_CALLER_CHECKS" reader "$work/input/details" "$work/input/sources" "$out/DeferredSequence.log" \
        "$clocks/first/trials.csv" "$clocks/chain/first/trials.csv" >"$work/edits"
    object=DeferredImage.olean
    proofs=8
else
    read -r _ _ address _ <"$work/input/addresses"
    "$audit" llvm "$work/input/body" "$work/input/listing" "$address" >"$work/llvm"
    trials=$archive/retest/hold-delta/trials.csv
    "$audit" reader "$out/DeferredFrame.lean" "$out/DeferredLinked.log" "$out/DeferredOutput.log" \
        "$trials" >"$work/edits"
    object=DeferredCode.olean
    files=(DeferredFrame.lean DeferredLinked.log DeferredOutput.log)
    proofs=3
fi
"$audit" "offline$suffix-edits" "$work" >"$work/labels"
if (( ! caller )); then
    for (( i=0; i<354; i++ )); do
        reject "LLVM byte mismatch at $i" "$MAKOTO_LLVM_BATCH" listing 5 "$address" 354 \
            "$work/input/listing" "$work/word$i"
    done
    for (( i=0; i<4; i++ )); do
        reject "$(<"$work/listings-reason$i")" "$MAKOTO_LLVM_BATCH" listing 5 "$address" 354 \
            "$work/listings$i" "$work/input/body"
    done
    for (( i=0; i<3; i++ )); do
        reject "$(<"$work/operands-reason$i")" sh "$here/deferred_verify.sh" --emit --archive "$previous" \
            --listing "$work/operands$i" --output "$work/changed$i"
    done
fi

for (( i=0; i<proofs; i++ )); do
    if (( caller )); then
        file=$(<"$work/proof-file$i")
        [[ $file != */* ]] || exit 1
        case $file in
            Deferred*.lean) reason='source differs' ;;
            DeferredSequence.log) reason='unexpected dependencies' ;;
            *) exit 1 ;;
        esac
    else
        file=${files[i]}
        reason=$(<"$work/proof-reason$i")
    fi
    mv "$copy/$file" "$work/saved"
    mv "$work/proof$i" "$copy/$file"
    reject "$reason" derive "$copy"
    mv "$work/saved" "$copy/$file"
done
printf ' ' >>"$copy/$object"
reject 'changed data' qualify "$copy"
if (( caller )); then
    : >"$copy/$object"
    reject 'different proof rebuild' "$STACK_CHECKS" archive-rebuild "$out" "$copy"
    cp "$out/$object" "$copy/$object"
    : >"$copy/DeferredCode.olean"
    reject 'changed batch rebuild' inventory "$copy"
    cp "$out/DeferredCode.olean" "$copy/DeferredCode.olean"
    : >"$copy/extra.log"
    reject 'caller proof inventory' inventory "$copy"
    reject 'bound caller' derive "$copy" "$work/meta1"
    for (( i=0; i<4; i++ )); do
        if (( i < 2 )); then mode=--slices; else mode=--chain; fi
        reject "$(<"$work/clocks-reason$i")" "$CALLER_CONSISTENCY" "$mode" "$work/clocks$i"
    done
    "$CALLER_CONSISTENCY" --summary "$work/tie0" >"$work/tie"
    prefix --controls >"$work/prefix"
else
    "$CALLER_CONSISTENCY" --trials "$trials" >"$work/baseline"
    check_repeat() {
        "$CALLER_CONSISTENCY" --trials "$work/clocks0" >"$work/observed" || return 1
        "$audit" offline-trials "$work"
    }
    reject "$(<"$work/clocks-reason0")" check_repeat
    reject "$(<"$work/clocks-reason1")" "$CALLER_CONSISTENCY" --trials "$work/clocks1"
fi
"$audit" "offline$suffix-controls" "$work"
