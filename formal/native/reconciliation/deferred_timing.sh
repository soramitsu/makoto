#!/usr/bin/env bash
# Replay the full pair of deferred campaigns or one fixed prefix of the
# third campaign. Only local tools execute, using archived data as input.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"

usage() {
    echo 'usage: bash deferred_timing.sh --previous DIR --campaign DIR [--scope NAME [--controls]]'
    echo 'scopes: matched-first per-row-first per-row-repeat slices matched-chain chains'
}
bad() { usage >&2; exit 2; }
previous='' campaign='' scope='' controls=0 single=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --controls) controls=1; shift; continue ;;
        --single) single=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --previous) previous=$2 ;;
        --campaign) campaign=$2 ;;
        --scope) scope=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $previous && $campaign ]] || bad
if (( controls )); then [[ $scope ]] || bad; fi
if (( single )); then [[ ! $scope ]] || bad; fi
reservation_init
reader=${CALLER_CONSISTENCY:-$(build_reader caller_consistency)}
benchmark="$here/../../../crates/makoto-cgen/benchmarks/reconciliation/delta_runs.py"
observe() { "${PYTHON:-python3.12}" -OB "$benchmark" "$base" "$@"; }

if [[ ! $scope ]]; then
    base=$previous/delta-run
    "$reader" --study-inventory "$campaign" >/dev/null
    if (( single )); then
        "$reader" --earlier single "$previous" "$campaign" >"$work/rows"
        observe --observations "$campaign" >"$work/latest"
        "$reader" --stats-single "$work/rows" "$work/latest" "$campaign"
    else
        "$reader" --study-inventory "$previous" >/dev/null
        "$reader" --earlier pair "$previous" "$campaign" >"$work/rows"
        observe --observations "$previous" >"$work/first"
        observe --observations "$campaign" >"$work/latest"
        "$reader" --stats-pair "$work/rows" "$work/first" "$previous" "$work/latest" "$campaign"
    fi
    exit
fi

base=$previous/validation/delta-run
checker=${MAKOTO_CALLER_CHECKS:-$(build_reader caller_checks)}
observe --harness >"$work/harness"
plan() { "$checker" scope "$1" "$work/harness"; }
plan "$scope" >"$work/plan"
"$reader" --study-prefix "$campaign" "$work/plan" >/dev/null
if (( ! controls )); then
    "$reader" --earlier prefix "$previous" "$campaign" "$work/plan" >"$work/rows"
    observe --observations "$campaign" --plan "$work/plan" >"$work/latest"
    "$reader" --stats-prefix "$work/rows" "$work/latest" "$campaign" "$previous" "$work/plan"
    exit
fi

# Change only our private copy and require the intended failure each time.
reject() {
    local name=$1 reason=$2
    shift 2
    if "$@" >"$work/out" 2>"$work/errors" || [[ -s $work/out ]]; then
        echo "accepted $name" >&2
        exit 1
    fi
    if ! grep -Fq "$reason" "$work/errors"; then
        cat "$work/errors" >&2
        exit 1
    fi
    printf '"%s"\n' "$name" >>"$work/labels"
}
root=$work/copy
cp -R "$campaign" "$root"
first=$root/study/comparisons/delta/first
trial=$first/trials.csv
manifest=$first/manifest.json
check() { "$reader" --study-prefix "$root" "${1:-$work/plan}"; }
if [[ $scope == slices ]]; then plan matched-first >"$work/other"; else plan slices >"$work/other"; fi
"$checker" prefix "$manifest" "$trial" >"$work/edits"
"$reader" --study-edits "$work" "$work/other" "$work/edits" >/dev/null
reject 'wrong scope' 'timing files disagree' check "$work/other"
reject 'unknown scope' 'unknown timing scope' plan custom
mv "$root/scope.json" "$work/original"
mv "$work/scope" "$root/scope.json"
reject relabeled 'changed timing' check
mv "$work/original" "$root/scope.json"
mv "$manifest" "$work/original"
mv "$work/changed" "$manifest"
reject manifest noncanonical check
mv "$work/original" "$manifest"
cp "$trial" "$root/extra.csv"
reject undeclared 'timing files disagree' check
rm "$root/extra.csv"
ln -s "$trial" "$root/extra.csv"
reject indirect 'indirect timing input' check
rm "$root/extra.csv"
mv "$work/short" "$trial"
reject short 'incomplete or repeated clocks' "$reader" --trials "$trial"
"$reader" --earlier pair "$previous/validation" "$previous/retest" >"$work/rows"
"$reader" --stats-history "$work/rows" "$previous" >/dev/null
cp "$previous/retest/study/comparisons/delta/first/trials.csv" "$trial"
reject 'prior clocks' 'incomplete or repeated clocks' "$reader" --earlier prefix "$previous" "$root" "$work/plan"
rm "$trial"
reject omitted 'timing files disagree' check
"$reader" --study-labels "$work/labels"
