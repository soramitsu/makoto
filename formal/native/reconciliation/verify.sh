#!/usr/bin/env bash
# Recheck the original 844-goal batch release. Only execute trusted tools
# supplied independently of the release and generated proof modules.
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"
# shellcheck source=batch_sources.sh
source "$(dirname "$0")/batch_sources.sh"
# shellcheck source=baseline_controls.sh
source "$(dirname "$0")/baseline_controls.sh"
usage() {
    echo 'usage: verify.sh --archive DIR --tools DIR --output NEW [--lean-bin DIR] [--mutations]'
    echo '       verify.sh --archive-controls --archive DIR --tools DIR'
    echo '       verify.sh --source-controls PACKAGE'
}
bad() { usage >&2; exit 2; }
archive='' tools='' output='' lean='' edits='' controls='' original=''
if [[ $# == 1 && $1 == --recipe ]]; then
    here=$(cd "$(dirname "$0")" && pwd -P)
    exec "${PYTHON:-python3.12}" -OB "$here/../../../crates/makoto-cgen/benchmarks/reconciliation/mixes.py" --recipe
fi
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --archive-controls) controls=yes; shift; continue ;;
        --mutations) edits=yes; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    arg=$2
    [[ $arg == /* ]] || arg=$PWD/$arg
    case $1 in
        --archive) archive=$arg ;;
        --tools) tools=$arg ;;
        --output) output=$arg ;;
        --lean-bin) lean=$arg ;;
        --source-controls) original=$arg ;;
        *) bad ;;
    esac
    shift 2
done
if [[ $original ]]; then
    [[ ! $controls && ! $archive && ! $tools && ! $lean && ! $output && ! $edits ]] || bad
    reservation_init
    baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
    source_controls "$original" "$work/source-controls"
    exit
fi
[[ $archive && $tools ]] || bad
if [[ $controls ]]; then
    [[ ! $output && ! $lean && ! $edits ]] || bad
    count_init
    baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
    benchmark mixes --recipe >"$work/recipe"
    archive_controls "$archive" "$work/archive-controls"
    exit
fi
[[ $output && ! -e $output && ! -L $output ]] || bad
if [[ ! $lean ]]; then
    lean=$(command -v lean) || bad
    lean=$(dirname "$lean")
fi
[[ -x $lean/lean && -x $lean/leanchecker ]] || bad
mkdir "$output"
output=$(cd "$output" && pwd -P)
batch_init
baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
batch=${BATCH_CONTROLS:-$(build_reader batch_controls)}
rows=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
timed=${TIMED_CLOSURE:-$(build_reader timed_closure)}
release=${BATCH_RELEASE:-$(build_reader batch_release)}
replay=${TIMING_REPLAY:-$(build_reader replay)}
export TIMING_REPLAY="$replay"
family=baseline
freeze_tools
private_copy "$archive" "$work/archive"
archive=$work/archive
benchmark mixes --recipe >"$work/recipe"
release_inputs "$archive" 844 >"$work/manifest"
time_release "$archive" >"$work/timing"

mkdir "$work/original"
batch_original "$work/original" "$archive" yes "$edits"
cp "$work/original/checked" "$work/projection"
if [[ $edits ]]; then
    printf baseline-edits >"$work/mode"
    batch_edits "$work/original"
else
    printf baseline >"$work/mode"
fi
"$baseline" proof-stage "$here" "$work" "$output" >"$work/prior"
cp "$work/names" "$work/order"
bash "$here/lean_schedule/compile.sh" "$work" "$output" "$lean" "$schedule" '' ''
replay_release 844
if [[ $edits ]]; then
    source_controls "$archive/package" "$work/source-controls" >"$work/source-edits"
    "$replay" "$work/manifest" "$archive/trials.csv" "$archive/measurement.log" --mutations >"$work/time-edits"
    archive_controls "$archive" "$work/archive-controls" >"$work/archive-edits"
fi
"$baseline" proof-report "$here" "$work" "$output" >"$work/report"
cp "$work/report" "$output/report.json"
cat "$work/report"
