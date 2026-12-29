#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/proof.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_counter_rebase.sh --bundle DIR --combined DIR --observed FILE
       [--stage rebase|weights|vacancy|inner] [--rebase-observed FILE]
       (--report NEW | --check-report FILE) [--checked-dependencies DIR ...]
       [--harness FILE] [--objects NEW] [--emit NEW] [--jobs 1|2]
USAGE
}
trusted=()
bundle='' combined='' observed='' prefix='' harness='' objects='' emit='' report='' archive=''
stage=rebase jobs=1
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || fail "Missing value after $1"
    case $1 in
        --bundle) bundle=$2 ;;
        --combined) combined=$2 ;;
        --stage) stage=$2 ;;
        --observed) observed=$2 ;;
        --rebase-observed) prefix=$2 ;;
        --harness) harness=$2 ;;
        --checked-dependencies) trusted+=("$(cd "$2" && pwd -P)") ;;
        --emit) emit=$2 ;;
        --objects) objects=$2 ;;
        --jobs) jobs=$2 ;;
        --report) report=$2 ;;
        --check-report) archive=$2 ;;
        *) fail "Unknown option $1" ;;
    esac
    shift 2
done
[[ $bundle && $combined && $observed ]] || fail 'Supply --bundle, --combined and --observed'
case $stage in
    rebase) [[ ! $prefix ]] || fail 'Omit --rebase-observed for rebase' ;;
    weights|vacancy|inner) [[ $prefix ]] || fail 'Missing --rebase-observed' ;;
    *) fail 'Unknown stage' ;;
esac
[[ $jobs == 1 || $jobs == 2 ]] || fail 'Expected --jobs 1 or 2'
[[ ! $objects || $stage == weights ]] || fail 'Only weights keeps objects'
[[ ! $harness || $stage == rebase || $stage == weights ]] || fail 'The harness captures only prefix or suffix'
[[ ( $report && ! $archive ) || ( $archive && ! $report ) ]] || fail 'Choose exactly one report mode'
if [[ $archive && ( $harness || $objects || ${#trusted[@]} != 0 ) ]]; then
    fail 'A recorded comparison cannot use an observer or checked objects'
fi
for dest in "$emit" "$objects" "$report"; do if [[ $dest ]]; then require_new "$dest"; fi; done
if [[ $harness ]]; then require_new "$observed"; fi
combined=$(cd "$combined" && pwd -P)
loan_job
observer_init
release_record "$combined" 24 >"$out/release"
if [[ $harness ]]; then
    if [[ $stage == rebase ]]; then capture "$combined" "$harness" 0 16 "$observed"
    else capture "$combined" "$harness" 16 24 "$observed"; fi
fi
if [[ $stage == rebase ]]; then
    owner=$bundle
    if [[ -d $bundle/ownership ]]; then owner=$bundle/ownership; fi
    loan_parents "$owner" "$job/loan-map"
    rebase_extension "$combined" "$owner" "$observed" "$out"
    rebase_projection "$out" "$job/loan-map"
    audit=LoanRebaseAudit
    pin=$(label "$rebase_plan" /report)
else
    machine_parents "$bundle"
    if [[ $stage != weights ]]; then machine_extension "$combined"; fi
    cp "$out/release" "$job/counter-release"
    prepare_suffix "$combined" "$prefix" "$observed"
    if [[ $stage == weights ]]; then
        out=$job/weights
        weight_projection "$out" "$job/parents" "$job/rebase" "$job/claims"
        audit=LoanWeightsAudit
        pin=$(label "$cases/weights.json" /pin)
    else
        stack_projection "$stage" "$job" "$out"
        name=$(label "$cases/$stage.json" /exercise)
        audit=${name%Exercise}Audit
    fi
fi
echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) $stage proof modules."
if [[ $emit ]]; then
    record text "$audit" "$out/audit" >"$out/audit-map"
    extra=()
    if [[ -f $out/vm ]]; then extra=("$out/extra"); fi
    extend "$out/prior" "$out/source" "$out/audit-map" ${extra[@]+"${extra[@]}"} >"$out/emit"
    mkdir "$emit"
    "$S1_PACKAGE" incremental "$out/emit" "$emit" >/dev/null
fi
if [[ $archive ]]; then
    if [[ $stage == rebase || $stage == weights ]]; then
        joint guard "$archive" "$pin" >/dev/null
        joint checked "$out/inputs" "$archive" >"$out/rebuilt"
        pretty "$out/rebuilt" >"$out/report"
        cmp "$archive" "$out/report"
    else
        loan archive "$cases/$stage.json" "$out/inputs" "$archive" >/dev/null
    fi
    echo 'Matched proof, release, observations and report. No Lean execution in this mode.'
    exit
fi
[[ $(lean --version) == 'Lean (version 4.30.0,'* ]] || fail 'Requires Lean 4.30.0'
begin_proof "$out"
if [[ $stage == rebase || $stage == weights ]]; then
    save_record json inputs "$out/inputs" json replay "$out/logs" lines assumptions "$out/assumptions" >"$out/report"
    joint checked "$out/inputs" "$out/report" >/dev/null
else
    cp "$out/vm" "$tree/$name.lean"
    joint_lean "$tree" --run "$name.lean" | tee "$out/execution"
    save_record json inputs "$out/inputs" json replay "$out/logs" lines assumptions "$out/assumptions" \
        lines vm "$out/execution" >"$out/report"
    loan record "$cases/$stage.json" "$out/inputs" "$out/report" >/dev/null
fi
if [[ $objects ]]; then
    mkdir "$objects"
    joint keys "$out/source" . >"$out/names"
    while read -r module || [[ $module ]]; do cp "$tree/$module.lean" "$tree/$module.olean" "$objects/"; done <"$out/names"
fi
publish "$out/report" "$report"
echo "Wrote $report"
