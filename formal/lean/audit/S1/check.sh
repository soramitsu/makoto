#!/usr/bin/env bash
# Reobserve checked 0.2 Core and kernel-check its rule-2 execution proofs.
set -euo pipefail
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
lean=$(cd "$s1/../.." && pwd -P)
usage() {
    cat <<'HELP'
usage: bash check.sh [--release] [--controls] [--jobs N] [--kamotsu PATH]
                     [--heap-only | --reserve-storage | --task-rights | --drops-only]
--release          Build the Rust observer in release mode
--controls         Check changed programs and malformed inventories
--jobs N           Maximum parallel Lean and leanchecker pairs
--kamotsu PATH     Verify cold native releases and compare locked rebuilds
--heap-only        Replay heap contract proofs and production controls
--reserve-storage  Replay vector reservation, storage and owner proofs
--task-rights      Replay task ownership, progress and bounded termination
--drops-only       Replay field drops and the Core validator matrix
HELP
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
scope=plain release=0 controls=0 verify=0 jobs=
choose() {
    [[ $scope == plain ]] || invalid 'Select only one audit scope'
    scope=$1
}
while (( $# )); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --release) release=1 ;;
        --controls) controls=1 ;;
        --heap-only) choose heap ;;
        --reserve-storage) choose reserve ;;
        --task-rights) choose worker ;;
        --drops-only) choose drops ;;
        --jobs|--kamotsu)
            [[ $# -ge 2 && -n $2 ]] || invalid "Missing value after $1"
            if [[ $1 == --jobs ]]; then jobs=$2; else KAMOTSU=$2; verify=1; fi
            shift ;;
        --jobs=*) jobs=${1#*=}; [[ $jobs ]] || invalid 'Missing job count' ;;
        --kamotsu=*) KAMOTSU=${1#*=}; [[ $KAMOTSU ]] || invalid 'Missing compiler'; verify=1 ;;
        *) invalid "Unknown option $1" ;;
    esac
    shift
done
if [[ ! $jobs ]]; then
    case "$scope" in reserve|worker) jobs=1 ;; *) jobs=2 ;; esac
fi
[[ $jobs =~ ^[0-9]+$ && ${#jobs} -le 9 ]] || invalid 'Expected a positive job count'
jobs=$((10#$jobs))
if [[ $scope == worker ]]; then
    (( jobs >= 1 )) || invalid 'jobs must be positive'
else
    (( jobs >= 1 && jobs <= 5 )) || invalid 'jobs must be in 1..5'
fi
case "$scope" in
    worker|reserve) (( ! controls )) || invalid 'storage and task checks include their own controls' ;;
    drops) (( ! controls && ! verify )) || invalid '--drops-only runs its own validator controls and does not produce releases' ;;
    plain) if (( controls )); then scope=controls; fi ;;
esac
version=$(<"$lean/lean-toolchain")
version=${version##*:v}
actual=$(lean --version)
[[ $actual == "Lean (version $version,"* ]] || { echo "expected Lean $version, found $actual" >&2; exit 1; }

work=$(mktemp -d "${TMPDIR:-/tmp}/s1-replay.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
directory="$work/lean"
mkdir "$directory"
source "$s1/production/operations.sh"
source "$s1/production/generate.sh"
source "$s1/production/replay.sh"
production_init
if [[ $scope != drops ]]; then
    renderer_init
    export S1_RENDER_DRIVER="$renderer"
fi
case "$scope" in
    plain|controls|drops) matrix_init; export S1_MATRIX_DRIVER="$matrix" ;;
esac
case "$scope" in
    plain) sh "$s1/inventory.sh" ;;
    controls|heap|reserve) sh "$s1/inventory.sh" --controls ;;
esac
replay_scope
