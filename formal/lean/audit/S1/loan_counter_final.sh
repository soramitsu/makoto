#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/proof.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_counter_final.sh --bundle DIR --combined DIR
       [--stage final|goals|direct|control|nested] [--trace FILE]
       [--nested DIR] [--rebase FILE --weights FILE]
       (--out NEW | --archive DIR) [--trusted DIR ...] [--jobs 1|2]
       bash loan_counter_final.sh --literal DIR
       bash loan_counter_final.sh --stage nested --release --nested NEW
         --kamotsu FILE --observer FILE --trace NEW
USAGE
}
stage=final jobs='' release=0
destination='' archive='' bundle='' combined='' trace='' nested='' literal='' kamotsu='' observer='' rebase='' weights=''
loan_options 'stage bundle combined trace nested kamotsu observer rebase weights trusted jobs out archive literal' release "$@"
if [[ $literal ]]; then
    [[ ! $archive && ! $destination && $release == 0 ]] || fail 'Choose only --literal'
    loan_job
    release_record "$literal" 24 >"$out/release"
    literal "$literal"
    exit
fi
if (( release )); then
    [[ $stage == nested && $nested && $kamotsu && $observer && $trace && ! $archive && ! $destination ]] || fail 'Missing nested release arguments'
    require_new "$nested"
    require_new "$trace"
    release_observer=$observer
    loan_job
    release_variant nested "$nested" "$kamotsu" "$release_observer" "$trace"
    release_record "$nested" 27
    cat "$job/executed" "$job/refused"
    exit
fi
proof_output
[[ $bundle && $combined ]] || fail 'Supply --bundle and --combined'
case $stage in
    final) [[ $rebase && $weights ]] || fail 'Supply --rebase and --weights' ;;
    goals) [[ $destination ]] || fail 'Goals needs --out' ;;
    nested) [[ $trace && $nested ]] || fail 'Supply --trace and --nested' ;;
    direct|control) [[ $trace ]] || fail 'Supply --trace' ;;
    *) fail 'Unknown proof stage' ;;
esac
loan_job
if [[ $stage == goals ]]; then
    release_record "$combined" 24 >"$out/release"
    claims_source "$combined" "$bundle" "$out"
    machine_parents "$bundle"
    closure "$job/parents" CoreVCMixedAuthenticated >"$out/prior"
    begin_proof "$out"
    joint groups "$out/logs" "$out/source" >"$out/lines"
    loan claims_log "$out/lines" >/dev/null
    extend "$out/prior" "$out/source" >"$out/complete"
    digest_map "$out/complete" >"$out/digests"
    record number trusted "$trusted_count" json modules "$out/digests" json reports "$out/logs" >"$out/details"
    extend "$out/details" "$out/counts" >"$out/record"
    pretty "$out/record" >"$out/report"
    mkdir "$destination"
    cp "$out/text" "$destination/LoanCounterClaims.lean"
    cp "$out/report" "$destination/report.json"
    cat "$out/counts"; echo
    exit
fi
prepare_counter "$combined"
plan=$cases/$stage.json
if [[ $stage == final ]]; then
    prepare_suffix "$combined" "$rebase" "$weights"
    final_projection "$job" "$combined" "$out"
else
    folder=$combined
    trace_pin=$counter_trace
    if [[ $stage == nested ]]; then
        folder=$nested
        release_record "$nested" 27 >"$out/release"
        trace_pin=$(label "$plan" /trace)
    fi
    execution_projection "$stage" "$job" "$nested" "$out"
fi
digest_map "$out/prior" >"$out/before"
digest_map "$out/source" >"$out/modules"
if [[ $stage == final ]]; then
    record json prior "$out/before" json final "$out/modules" digest audit "$out/audit" \
        string release "$counter_pin" >"$out/inputs"
    save_record json inputs "$out/inputs" >"$out/expected"
    if [[ $archive ]]; then
        cmp "$archive/LoanCounterLiteral.lean" "$out/literal"
    else
        begin_proof "$out"
        loan changed "$cases/Changed.lean.in" >"$out/edits"
        negative_claims "$out/edits" published
        joint first "$out/edits" >"$out/refused"
        save_record json inputs "$out/inputs" json logs "$out/logs" lines checks "$out/assumptions" \
            json refused "$out/refused" number trusted "$trusted_count" >"$out/report"
    fi
else
    record digest audit "$out/audit" digest vm "$out/vm" >"$out/scripts"
    if [[ $stage == nested ]]; then
        record json prior "$out/before" json modules "$out/modules" json scripts "$out/scripts" \
            json identity "$out/release" >"$out/inputs"
    else
        record json prior "$out/before" json modules "$out/modules" json auxiliary "$out/scripts" \
            string release "$counter_pin" >"$out/inputs"
    fi
    if [[ $archive ]]; then
        execution=$archive/executions.jsonl
    else
        begin_proof "$out"
        main=$(label "$plan" /main)
        cp "$out/vm" "$tree/$main"
        execution=$out/executions.jsonl
        joint_lean "$tree" --run "$main" "$(absolute "$folder/core.json")" >"$execution"
    fi
    check_compare "$trace" "$execution" "$trace_pin" "$out/checked"
    record json inputs "$out/inputs" json comparison "$out/checked.comparison" json mutations "$out/checked.mutations" >"$out/expected"
    if [[ ! $archive ]]; then
        record json reports "$out/logs" lines axioms "$out/assumptions" number trusted "$trusted_count" >"$out/measured"
        extend "$out/expected" "$out/measured" >"$out/record"
        pretty "$out/record" >"$out/report"
    fi
fi
if [[ $archive ]]; then
    loan counter_archive "$plan" "$out/expected" "$archive/report.json" >/dev/null
    echo "Matched $stage proof inputs and recorded results. No Lean execution."
else
    loan counter_record "$plan" "$out/expected" "$out/report" >/dev/null
    mkdir "$destination"
    if [[ $stage == final ]]; then cp "$out/literal" "$destination/LoanCounterLiteral.lean"
    else cp "$execution" "$destination/"; fi
    cp "$out/report" "$destination/report.json"
    echo "Wrote $destination/report.json"
fi
