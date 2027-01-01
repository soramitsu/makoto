#!/usr/bin/env bash
# Replay the grouped qualification entirely as data, or exercise the 113
# independent input changes. Never run a driver or binary from the archive.
set -euo pipefail
# shellcheck source=selector_archive.sh
source "$(dirname "$0")/selector_archive.sh"
usage() { echo 'usage: grouped_archive.sh --archive DIR [--controls]'; }
bad() { usage >&2; exit 2; }
archive='' controls=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --archive) [[ $# -ge 2 ]] || bad; archive=$2; shift ;;
        --archive=*) archive=${1#*=} ;;
        --controls) controls=1 ;;
        *) bad ;;
    esac
    shift
done
[[ $archive && $archive != --* ]] || bad
[[ $archive == /* ]] || archive=$PWD/$archive
family=grouped goals=1633 modules=54
run=$archive/grouped-run
base=$archive/run
previous=$archive/room-run
tools=$archive/tools
archive_init
archive_readers
if (( controls )); then
    prepare_copy
    study_image controls
else
    prepare_study
    study_image project
    for run_id in first repeat; do
        benchmark mixes "$previous" --room --headroom --profiles "$archive/retained/$run_id" >"$work/$run_id"
    done
    benchmark room_chain "$previous" --replay "$archive/retained/chain" >"$work/chain"
    benchmark grouped_runs "$run" --replay "$archive" >"$work/comparison"
    benchmark grouped_runs "$run" --replay "$archive" --markdown >"$work/comparison.md"
    reader timing
    reader replay >"$work/release-summary"
    echo 'Five native releases and the eight-file candidate package agree'
    cat "$work/release-summary"
    n=$("$mutations" source-grouped "$archive" "$catalog")
    [[ $n == 43 ]] || { echo "expected 43 changed sources, found $n" >&2; exit 1; }
    "$adapter" controls "$start" "$target" "$work/bridge" >"$work/adapter"
fi

spans() {
    "$adapter" spans "$1" "$here/AdapterGuard.lean" "$here/DescriptorMemory.lean" "$here/AdapterExit.lean"
}
spans "$work/bridge" >"$work/spans"
"$mutations" adapter "$work/bridge" >"$work/span-edits"
reader spans >"$work/span-plan"
while IFS=$'\t' read -r key part label reason; do
    [[ $part == adapter ]] || { echo "the plan changes another file: $part" >&2; exit 1; }
    reject "$label" "$reason" spans "$work/$key"
done <"$work/span-plan"
projection_controls grouped
witness_name
{ cat "$current/selfcheck.rs"; printf ' '; } >"$work/alternate"
"$mutations" grouped "$current/measure" "$work/body" "$current/$witness" \
    "$work/alternate" "$previous/kernel.o" "$witness" >"$work/machine-edits"
rehashed_controls "$current" grouped
if (( controls )); then reader controls; exit; fi
reader controls >"$work/inputs"
benchmark room_linux --archive "$archive" --grouped >"$work/linux"
benchmark p4_native_tests --archive "$archive" >"$work/p4"
reader results
