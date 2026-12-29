#!/usr/bin/env bash
# Reobserve nested Core loans and replay their original statement proofs.
set -euo pipefail
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
lean=$(cd "$s1/../.." && pwd -P)
usage() {
    cat <<'HELP'
usage: bash nested_loans.sh [--regions | --program] [--release] [--jobs N] [--kamotsu PATH]
--regions      Audit multi-root array and vector loans
--program      Include the whole-program bridge
--release      Build the Rust observer in release mode
--jobs N       Maximum concurrent Lean and leanchecker pairs
--kamotsu PATH Verify coverage, native releases, locked rebuilds and refusals
HELP
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
scope=plain jobs=1 release=0 verify=0
while (( $# )); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --regions|--program)
            [[ $scope == plain ]] || invalid 'Select only one audit scope'
            scope=${1#--} ;;
        --release) release=1 ;;
        --jobs|--kamotsu)
            [[ $# -ge 2 && -n $2 && $2 != --* ]] || invalid "Missing value after $1"
            if [[ $1 == --jobs ]]; then jobs=$2; else KAMOTSU=$2; verify=1; fi
            shift ;;
        --jobs=*) jobs=${1#*=} ;;
        --kamotsu=*) KAMOTSU=${1#*=}; [[ $KAMOTSU ]] || invalid 'Missing compiler'; verify=1 ;;
        *) invalid "Unknown option $1" ;;
    esac
    shift
done
[[ $jobs =~ ^[0-9]+$ && ${#jobs} -le 9 ]] || invalid 'Expected a positive job count'
jobs=$((10#$jobs))
if (( jobs < 1 )) || { [[ $scope != regions ]] && (( jobs > 5 )); }; then
    invalid '--jobs must be positive and at most 5 for nested audits'
fi
version=$(<"$lean/lean-toolchain")
version=${version##*:v}
actual=$(lean --version)
[[ $actual == "Lean (version $version,"* ]] || { echo "expected Lean $version" >&2; exit 1; }

work=$(mktemp -d "${TMPDIR:-/tmp}/s1-nested.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
directory="$work/lean"
mkdir "$directory"
source "$s1/production/operations.sh"
source "$s1/production/replay.sh"
source "$s1/production/loans.sh"
if (( verify )); then
    freeze_compiler
    echo "Frozen kamotsu sha256 $digest"
fi
production_init
loans_init
loan_observer
nested_observations
nested_replay
if (( verify )); then
    [[ $(compiler_digest) == "$digest" ]] || { echo 'compiler changed during audit' >&2; exit 1; }
fi
