#!/usr/bin/env bash
# The independent source generators, receipt readers and replay checker
# all operate on the same private stage. Avoid building a different
# binary when an audit has already frozen its tools.
set -euo pipefail
joint_init() {
    local host
    host=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
    native=$(cd "$host/.." && pwd -P)
    s1=$(cd "$native/../lean/audit/S1" && pwd -P)
    machine_plan=$host/templates/machine.json
    machine_template=$host/templates/machine.lean.in
    build() { sh "$s1/service_build.sh" "$1" "$job/build-$1"; }
    S1_JOINT=${S1_JOINT:-$(build s1_joint)}
    S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
    S1_CALLS=${S1_CALLS:-$(build s1_calls)}
    S1_PRODUCTION_DRIVER=${S1_PRODUCTION_DRIVER:-$(build s1_production)}
    export S1_JOINT S1_PACKAGE S1_CALLS S1_PRODUCTION_DRIVER
}

mixed_parents() {
    local mixed=$1 output=$2
    bash "$s1/corevc_mixed.sh" --bundle "$mixed" --tree "$job/mixed" --check-report "$mixed/report.json"
    "$S1_PACKAGE" parent "$mixed/report.json" "$job/mixed" Count >"$output"
}

loan_parents() {
    local owner=$1 output=$2
    bash "$s1/nested_loan/borrow_certificate_link.sh" --bundle "$owner" --emit "$job/borrow"
    "$S1_JOINT" sources "$job/borrow" >"$output"
}

machine_parents() {
    local root=$1
    mixed_parents "$root/mixed" "$job/scalar-map"
    loan_parents "$root/ownership" "$job/loan-map"
    "$S1_JOINT" merge "$job/scalar-map" "$job/loan-map" >"$job/parents"
    printf '%s\n' CoreVCMixedCaller BorrowCertLinked AxiomCheck >"$job/roots"
    "$S1_PACKAGE" closure "$job/parents" "$job/roots" >"$job/prior.list"
    "$S1_JOINT" subset "$job/parents" "$job/prior.list" >"$job/prior"
}

machine_extension() {
    local combined=$1
    "$S1_JOINT" machine-release "$combined" "$machine_plan" >"$job/release"
    cp "$combined/core.json" "$job/core"
    "$S1_PRODUCTION_DRIVER" tree "$job/core" >"$job/tree"
    "$S1_JOINT" machine-sources "$job" "$machine_plan" "$s1" "$machine_template" >"$job/source"
    "$S1_JOINT" extend "$job/prior" "$job/source" >"$job/union"
    "$S1_JOINT" extend "$job/union" "$job/exercise-map" >"$job/all"
    printf '%s\n' LoanMachineSuspend LoanMachineExercise AxiomCheck >"$job/full-roots"
    "$S1_PACKAGE" closure "$job/all" "$job/full-roots" >"$job/reachable"
    "$S1_JOINT" exact "$job/all" "$job/reachable" >/dev/null
    "$S1_CALLS" theorems "$job/imports" "$job/modules" "$job/targets" >"$job/audit"
    "$S1_PACKAGE" digests "$job/prior" >"$job/prior-digests"
    "$S1_PACKAGE" digests "$job/source" >"$job/source-digests"
    "$S1_JOINT" machine-inputs "$job" >"$job/inputs"
    echo "Matched $(awk 'END {print NR}' "$job/prior.list") parent sources and 21 new proof modules."
}

# Replay the ordered module list with checked, private sources. A cached
# .olean is usable only with matching source at every dependency.
reuse_group() {
    local modules=$1 tree=$2 name rel obj root first
    shift 2
    "$S1_PACKAGE" incremental "$modules" "$tree" >"$job/import-layers"
    while read -r layer; do
        for name in $layer; do
            rel=${name//./\/}
            first=
            for root in "$@"; do
                if [[ -f $root/$rel.lean ]]; then
                    cmp "$root/$rel.lean" "$tree/$rel.lean"
                    if [[ ! $first ]]; then first=$root; fi
                fi
            done
            obj=$first/$rel.olean
            [[ $first && -f $obj ]] || { echo "Missing checked parent $name" >&2; return 1; }
            ln -s "$obj" "$tree/$rel.olean"
        done
    done <"$job/import-layers"
}

joint_replay() {
    local modules=$1 tree=$2 log=$3 jobs=$4 output=$5
    mkdir -p "$tree"
    mkdir "$log"
    "$S1_PACKAGE" incremental "$modules" "$tree" >"$log/layers"
    sh "$native/s1_package/replay.sh" "$tree" "$log" "$jobs" --modules-only
    "$S1_PACKAGE" transcript "$modules" "$tree" "$log" >"$output"
}

joint_lean() (
    local tree=$1
    shift
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    if [[ $1 == --run ]]; then ulimit -s "$(ulimit -H -s)"; fi
    lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" 2>&1
)

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    # The remaining downstream assemblers request selected stages only.
    [[ $# -ge 3 ]] || exit 2
    job=$2
    joint_init
    case $1 in
        mixed) mixed_parents "$3" "$job/scalar-map" ;;
        loan) loan_parents "$3" "$job/loan-map" ;;
        parents) machine_parents "$3" ;;
        extension)
            [[ $# == 4 ]] || exit 2
            cp "$4" "$job/prior"
            "$S1_PACKAGE" digests "$job/prior" >"$job/prior-digests"
            printf '%s\n' CoreVCMixedCaller BorrowCertLinked AxiomCheck >"$job/roots"
            "$S1_PACKAGE" closure "$job/prior" "$job/roots" >"$job/prior.list"
            machine_extension "$3" ;;
        *) exit 2 ;;
    esac
fi
