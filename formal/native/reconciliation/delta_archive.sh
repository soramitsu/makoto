#!/usr/bin/env bash
# Offline retained Delta evidence. The independent benchmark readers use
# replay mode throughout. Never run tools or load Lean objects from the input.
set -euo pipefail
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() { echo 'usage: delta_archive.sh --archive DIR [--independent]'; }
bad() { usage >&2; exit 2; }
archive='' mode=retained-summary
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --independent) mode=retained-independent ;;
        --archive) [[ $# -ge 2 ]] || bad; archive=$2; shift ;;
        --archive=*) archive=${1#*=} ;;
        *) bad ;;
    esac
    shift
done
[[ $archive && $archive != --* ]] || bad
[[ $archive == /* ]] || archive=$PWD/$archive
reservation_init
STACK_CHECKS=${STACK_CHECKS:-$(build_reader stack_checks)}
"$STACK_CHECKS" archive-identity "$archive" >"$work/identity"
rows=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
"$rows" retained-start "$work" >"$work/selectors"

python=${PYTHON:-python3.12}
bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
run=$archive/delta-run
out=$archive/proof
image=${MACHO_IMAGE:-$(build_reader image)}
timed=${TIMED_CLOSURE:-$(build_reader timed_closure)}
adapter=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
mutations=${ARCHIVE_MUTATIONS:-$(build_reader archive_mutations)}
series=${PROOF_SERIES:-${MAKOTO_PROOF_SERIES:-$(build_reader proof_series)}}
# Keep the benchmark source and oracle generators independent.
MAKOTO_DELTA_ROWS="$rows" bash "$here/carry_run.sh" --archive "$archive" \
    --delta-source --observe "$work" >"$work/observed"
cp "$run/measure" "$work/measure"
"$image" index "$work/measure" >"$work/index"
"$image" code "$work/measure" "$work/selectors" >"$work/code"
"$rows" retained-parts "$work" >"$work/addresses"
read -r start target <"$work/addresses"
"$adapter" project "$start" "$target" "$work/bridge" >"$work/adapter"
"$timed" frame "$work/body" >"$work/frame"
"$rows" retained-source "$here" "$archive" "$work" >"$work/source"
"$mutations" source-delta "$archive" "$here/goal_transitions/releases.json" >"$work/mutations"

"$rows" delta-project "$here" "$archive" >"$work/projected"
"$rows" delta-sources "$work/projected" >"$work/sources"
"$rows" retained-version "$archive" >"$work/version"
"$rows" delta-metadata "$work/projected" "$work/version" "$out/Headroom.log" >"$work/meta"
"$series" derive delta "$here/proof_series/derivations.json" "$work/sources" \
    "$work/meta" "$out" >"$work/proof-report"

set -- "$run" --delta --replay "$archive/seeds"
if [[ $mode == retained-independent ]]; then set -- "$@" --independent; fi
"$python" -OB "$bench/seed_checks.py" "$@" >"$work/seeds"
"$python" -OB "$bench/delta_checks.py" "$run" --replay "$archive/threshold" --controls >"$work/threshold"
"$python" -OB "$bench/delta_runs.py" "$run" --observations "$archive" >"$work/timings"
set -- "$archive/count-run" --replay "$archive/quiet"
"$python" -OB "$bench/count_runs.py" "$@" >"$work/quiet"
"$python" -OB "$bench/count_runs.py" "$@" --markdown >"$work/quiet.md"
"$rows" "$mode" "$archive" "$work"
