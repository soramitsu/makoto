#!/usr/bin/env bash
# Replay the four timing studies. No measured executable is run.
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"

usage() {
    echo 'usage: bash stack_timing.sh --previous CALLER --campaign FULL [--controls]'
}
bad() { usage >&2; exit 2; }
previous='' campaign='' controls=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --controls) controls=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --previous) previous=$2 ;;
        --campaign) campaign=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $previous && $campaign ]] || bad
reservation_init
reader=${CALLER_CONSISTENCY:-$(build_reader caller_consistency)}
base=$previous/arm/validation
"$reader" --series "$previous" "$campaign" >"$work/series"
set -- "$base/delta-run" --position-estimates "$work/series"
if (( ! controls )); then
    CALLER_CONSISTENCY="$reader" bash "$here/deferred_timing.sh" --single --previous "$base" \
        --campaign "$campaign" >"$work/full"
    set -- "$@" --full-report "$work/full"
fi
# Keep the independent benchmark's original floating-point intervals.
benchmark="$here/../../../crates/makoto-cgen/benchmarks/reconciliation/delta_runs.py"
"${PYTHON:-python3.12}" -OB "$benchmark" "$@" >"$work/diagnostics"
if (( ! controls )); then
    "$reader" --timing "$work/series" "$work/diagnostics"
    exit
fi
"$reader" --validate-history "$work/series" "$work/diagnostics" >/dev/null
stack=${STACK_CHECKS:-$(build_reader stack_checks)}
folder=$campaign/study/comparisons/delta
primary=$base/delta-run/trials.csv
"$stack" clocks "$folder/first/trials.csv" "$folder/chain/first/trials.csv" \
    "$campaign/hold-delta/trials.csv" \
    "$previous/chains/study/comparisons/difference/repeat/trials.csv" "$primary" \
    "$previous/arm/retest/hold-difference/trials.csv" >"$work/edits"

# Reuse the canonical identities of all unaffected samples. Check the
# specific diagnostic for each modification, including inventory changes.
mkdir "$work/errors"
reject() {
    local n=$1
    shift
    if "$reader" "$@" >"$work/stdout" 2>"$work/errors/$n" || [[ -s $work/stdout ]]; then
        echo "accepted timing change $n" >&2
        exit 1
    fi
}
for (( index=0; index<12; index++ )); do
    reject "$index" --edit "$primary" "$work/series" "$work/edits" "$index"
done
tree=$work/inventory
mkdir "$tree"
for study in study hold-delta hold-difference; do
    mkdir "$tree/$study"
    : >"$tree/$study.json"
    : >"$tree/$study.md"
done
: >"$tree/host-before.log"
: >"$tree/host-after.log"
"$reader" --inventory "$tree" >/dev/null
: >"$tree/other.csv"
reject 12 --inventory "$tree"
mv "$tree/other.csv" "$tree/study/trials.csv"
ln -s ../study/trials.csv "$tree/hold-delta/trials.csv"
reject 13 --inventory "$tree"
"$reader" --labels "$work/edits" "$work/errors"
