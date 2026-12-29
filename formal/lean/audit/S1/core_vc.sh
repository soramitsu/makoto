#!/usr/bin/env bash
# Check signed CoreVC statements, production examples and source controls.
set -euo pipefail
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
lean=$(cd "$s1/../.." && pwd -P)
usage() {
    cat <<'HELP'
usage: bash core_vc.sh [--controls | --widths | --calls | --rec | --loop]
                       [--release] [--jobs N] [--kamotsu PATH] [--report FILE]
--controls     Include three edits to the sample program
--release      Build the Rust observer in release mode
--jobs N       Maximum concurrent Lean and leanchecker pairs
--kamotsu PATH Verify native releases, locked rebuilds and refusals
--report FILE  Write the program identities and proof inventory after replay
HELP
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
mode=sample jobs=1 release=0 verify=0 report=
while (( $# )); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --controls|--widths|--calls|--rec|--loop)
            [[ $mode == sample ]] || invalid 'Select only one audit family'
            mode=${1#--} ;;
        --release) release=1 ;;
        --jobs|--report|--kamotsu)
            [[ $# -ge 2 && -n $2 && $2 != --* ]] || invalid "Missing value after $1"
            case "$1" in
                --jobs) jobs=$2 ;;
                --report) report=$2 ;;
                --kamotsu) KAMOTSU=$2; verify=1 ;;
            esac
            shift ;;
        --jobs=*) jobs=${1#*=} ;;
        --report=*) report=${1#*=}; [[ $report ]] || invalid 'Missing report path' ;;
        --kamotsu=*) KAMOTSU=${1#*=}; [[ $KAMOTSU ]] || invalid 'Missing compiler'; verify=1 ;;
        *) invalid "Unknown option $1" ;;
    esac
    shift
done
family=$mode controls=0 table=0 actual=- digest=-
case "$mode" in
    controls) family=sample; controls=1 ;;
    calls|loop|rec) controls=1; table=1 ;;
esac
[[ $jobs =~ ^[0-9]+$ && ${#jobs} -le 9 ]] || invalid 'Expected a positive job count'
jobs=$((10#$jobs))
(( jobs > 0 )) || invalid 'jobs must be positive'
if (( table )); then
    (( jobs <= 5 )) || invalid 'jobs must be in 1..5'
    version=$(<"$lean/lean-toolchain")
    version=${version##*:v}
    actual=$(lean --version)
    [[ $actual == "Lean (version $version,"* ]] || { echo "expected Lean $version" >&2; exit 1; }
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/s1-corevc.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
directory="$work/lean"
mkdir "$directory"
source "$s1/production/operations.sh"
source "$s1/production/generate.sh"
source "$s1/production/replay.sh"
source "$s1/production/core_vc.sh"
if (( verify && table )); then
    freeze_compiler
    echo "Frozen kamotsu sha256 $digest"
fi
production_init
renderer_init
core_observe
core_replay
if (( verify && table )); then
    [[ $(compiler_digest) == "$digest" ]] || { echo 'compiler changed during audit' >&2; exit 1; }
fi
if [[ $report ]]; then
    core_report > "$work/report"
    cat "$work/report" > "$report"
fi
