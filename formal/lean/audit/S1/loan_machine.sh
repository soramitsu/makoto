#!/usr/bin/env bash
# Combined scalar and nested-loan replay. Only the original producer's
# report is eligible for archive comparison. Fresh runs record new logs.
set -euo pipefail
usage() {
    cat <<'USAGE'
usage: bash loan_machine.sh --bundle DIR --combined DIR
       (--report NEW | --check-report FILE) [--jobs 1|2]
       [--checked-dependencies DIR ... | --dependency-report NEW]
       [--mutations] [--emit NEW-DIRECTORY]
USAGE
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
parents=()
report='' recorded='' dependencies='' emit='' bundle='' release='' mutations=0 jobs=1
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) mutations=1; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --jobs|--checked-dependencies|--report|--check-report|--dependency-report|--emit|--bundle|--combined)
            [[ $# -ge 2 && $2 != --* ]] || invalid "Missing value after $1"
            key=$1 value=$2; shift ;;
        *) invalid "Unknown option $1" ;;
    esac
    [[ $value ]] || invalid "Missing value after $key"
    case $key in
        --jobs) jobs=$value ;;
        --report) report=$value ;;
        --check-report) recorded=$value ;;
        --dependency-report) dependencies=$value ;;
        --checked-dependencies) parents+=("$(cd "$value" && pwd -P)") ;;
        --emit) emit=$value ;;
        --bundle) bundle=$value ;;
        --combined) release=$value ;;
        *) invalid "Unknown option $key" ;;
    esac
    shift
done
[[ $bundle && $release ]] || invalid 'Supply --bundle and --combined'
[[ $jobs == 1 || $jobs == 2 ]] || invalid 'Jobs must be 1 or 2'
[[ ( $report && ! $recorded ) || ( $recorded && ! $report ) ]] || invalid 'Select one replay mode'
if [[ $recorded && ( $dependencies || ${#parents[@]} != 0 ) ]]; then invalid 'Dependency options require --report'; fi
if [[ $dependencies && ${#parents[@]} != 0 ]]; then invalid 'Use --dependency-report on a cold run'; fi
if [[ $dependencies && $dependencies == "$report" ]]; then invalid 'Use separate report filenames'; fi
for dest in "$report" "$dependencies" "$emit"; do
    [[ ! $dest || ( ! -e $dest && ! -L $dest ) ]] || invalid "Expected fresh output: $dest"
done
combined=$(cd "$release" && pwd -P)
job=$(mktemp -d "${TMPDIR:-/tmp}/loan-machine.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' INT TERM HUP
source "$(dirname "$0")/../../../native/s1_joint/host.sh"
joint_init
machine_parents "$bundle"
machine_extension "$combined"

if (( mutations )); then
    copy=$job/changed
    mkdir "$copy"
    cp -R "$combined/." "$copy/"
    rejected() {
        local rc=0
        "$S1_JOINT" machine-release "$copy" "$machine_plan" >"$job/rejected-output" 2>"$job/error" || rc=$?
        [[ $rc == 1 && ! -s $job/rejected-output && -s $job/error ]]
    }
    count=0
    for file in "$copy/arith.ofuda" "$copy/core.json" "$copy/arith.evidence/"*; do
        cp "$file" "$job/before"
        printf ' ' >>"$file"
        rejected
        mv "$job/before" "$file"
        count=$((count+1))
    done
    [[ $count == 26 ]] || exit 1
    printf 'extra' >"$copy/arith.evidence/extra"
    rejected
    rm "$copy/arith.evidence/extra"
    "$S1_JOINT" machine-release "$copy" "$machine_plan" >"$job/restored"
    cmp "$job/release" "$job/restored"
    echo 'Verified 27 release mutations and restored input.'
fi
if [[ $emit ]]; then
    mkdir "$emit"
    "$S1_PACKAGE" incremental "$job/all" "$emit" >/dev/null
fi
if [[ $recorded ]]; then
    "$S1_JOINT" machine-check "$job" "$machine_plan" "$recorded" >/dev/null
    echo 'Matched the recorded evidence. No Lean execution in this mode.'
    exit
fi
lean --version >"$job/version"
[[ $(<"$job/version") == 'Lean (version 4.30.0,'* ]] || { echo 'Expected Lean 4.30.0' >&2; exit 1; }
tree=$job/lean
mkdir "$tree"
if [[ ${#parents[@]} != 0 ]]; then
    reuse_group "$job/prior" "$tree" "${parents[@]}"
    echo 'Using previously checked parent objects.'
else
    joint_replay "$job/prior" "$tree" "$job/initial" "$jobs" "$job/prior-replay"
    if [[ $dependencies ]]; then
        "$S1_JOINT" dependencies "$job/prior-digests" "$job/prior-replay" >"$job/dependency"
        "$S1_PACKAGE" encode "$job/dependency" >"$job/dependency.json"
        ( set -C; cat "$job/dependency.json" >"$dependencies" )
    fi
fi
joint_replay "$job/source" "$tree" "$job/extension" "$jobs" "$job/proof-replay"
joint_lean "$tree" --stdin <"$job/audit" | tee "$job/assumptions"
cp "$job/exercise" "$tree/LoanMachineExercise.lean"
joint_lean "$tree" --run LoanMachineExercise.lean "$job/core" | tee "$job/vm"
"$S1_JOINT" machine-report "$job" "$machine_plan" >"$job/report"
( set -C; cat "$job/report" >"$report" )
echo "Replayed 21 proof modules. Wrote $report."
