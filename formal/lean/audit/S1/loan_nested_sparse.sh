#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/proof.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_nested_sparse.sh --bundle DIR (--work NEW | --archive DIR)
       [--stage claims|binding --nested DIR --observed FILE [--combined DIR] [--harness FILE]
        | --stage flow|sparse --dispatch DIR] [--checked DIR ...] [--jobs 1|2]
USAGE
}
jobs=1 stage=sparse
destination='' archive='' bundle='' combined='' nested='' observed='' dispatch='' harness=''
loan_options 'stage bundle combined nested observed dispatch harness checked trusted jobs out work archive' '' "$@"
proof_output
[[ $bundle ]] || fail 'Supply --bundle'
case $stage in
    claims) [[ $nested && $observed ]] || fail 'Supply --nested and --observed' ;;
    binding) [[ $combined && $nested && $observed ]] || fail 'Supply --combined, --nested and --observed' ;;
    flow|sparse) [[ $dispatch ]] || fail 'Supply --dispatch' ;;
    *) fail 'Unknown stage' ;;
esac
[[ ! $harness || ( $stage == claims && $destination ) ]] || fail 'A harness needs --stage claims with fresh output'
loan_job
if [[ $stage == claims || $stage == binding ]]; then
    observer_init
    mkdir "$job/receipts"
    release_record "$nested" 27 >"$job/receipts/release"
    if [[ $harness ]]; then capture "$(cd "$nested" && pwd -P)" "$harness" 0 27 "$observed"; fi
    machine_parents "$bundle"
    receipt_projection "$nested" "$bundle/ownership" "$observed" "$job/parents" "$job/receipts"
    if [[ $stage == claims ]]; then
        stage=receipts
        out=$job/receipts
    else
        release_record "$combined" 24 >"$job/counter-release"
        machine_extension "$combined"
        mkdir "$job/nested"
        execution_projection nested "$job" "$nested" "$job/nested"
        binding_projection "$nested" "$job/parents" "$job/nested" "$job/receipts" "$out"
    fi
else
    prepare_flow "$dispatch" "$stage"
    out=$job/$stage
fi
if [[ $stage != receipts ]]; then sparse_inputs "$stage" "$out"; fi
plan=$cases/$stage.json
echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) $stage modules."
if [[ $archive ]]; then
    loan archive "$plan" "$out/inputs" "$archive/report.json" >/dev/null
    echo "Matched $stage proof inputs and recorded checks. No Lean execution."
    exit
fi
if [[ $stage != receipts ]]; then tree=$(absolute "$destination"); fi
begin_proof "$out"
[[ $(awk 'END {print NR}' "$out/assumptions") == 1 && $(<"$out/assumptions") == 'Audited '* ]] || exit 1
if [[ $stage == sparse ]]; then
    n=$(joint size "$out/scans" .)
    : >"$out/dependencies"
    for ((i=0;i<n;i++)); do
        label "$out/scans" "/$i" >"$out/scan"
        joint_lean "$tree" --stdin <"$out/scan" | tee -a "$out/dependencies"
    done
    save_record json inputs "$out/inputs" json reports "$out/logs" lines axioms "$out/assumptions" \
        lines closure "$out/dependencies" >"$out/report"
else
    fields=(json inputs "$out/inputs" json logs "$out/logs" lines assumptions "$out/assumptions")
    if [[ $stage != receipts ]]; then
        loan altered "$cases/binding.json" "$s1/LoanNestedFinal.lean" >"$out/edits"
        negative_claims "$out/edits" all_statements
        joint first "$out/edits" >"$out/refused"
        if [[ $stage == binding ]]; then fields+=(json refused "$out/refused"); fi
    fi
    if [[ $stage != flow ]]; then fields+=(number trusted "$trusted_count"); fi
    save_record "${fields[@]}" >"$out/report"
fi
loan record "$plan" "$out/inputs" "$out/report" >/dev/null
if [[ $stage == receipts ]]; then mkdir "$destination"; fi
publish "$out/report" "$destination/report.json"
echo "Wrote $destination/report.json"
