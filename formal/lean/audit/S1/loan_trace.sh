#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/proof.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_trace.sh --bundle DIR (--out NEW | --archive DIR)
       [--stage trace|order|frame --combined DIR --nested DIR --rebase FILE --weights FILE
        [--trace FILE --nested-trace FILE] [--trusted DIR ...] |
        --stage cold --dispatch DIR [--controls]] [--jobs 1|2]
USAGE
}
jobs=1 stage=trace controls=0
destination='' archive='' bundle='' combined='' nested='' rebase='' weights='' trace='' nested_trace='' dispatch=''
loan_options 'stage bundle dispatch combined nested rebase weights trace nested-trace trusted jobs out archive' controls "$@"
proof_output
[[ $bundle ]] || fail 'Supply --bundle'
if [[ $stage == trace ]]; then
    [[ $trace && $nested_trace ]] || fail 'Supply --trace and --nested-trace for a trace comparison'
elif [[ $trace || $nested_trace ]]; then fail 'Only the trace stage compares executions'; fi
if [[ $stage == cold ]]; then
    [[ $dispatch && ! $combined && ! $nested && ! $rebase && ! $weights && ${#trusted[@]} == 0 ]] || fail 'Cold replay needs --dispatch without cached objects or per-stage paths'
    loan_job
    cold_projection "$dispatch" "$out"
    if [[ $archive ]]; then
        cold_archive "$archive/report.json" "$out"
    else
        [[ $(lean --version) == 'Lean (version 4.30.0,'* ]] || fail 'Requires Lean 4.30.0'
        joint_replay "$out/source" "$tree" "$job/full" "$jobs" "$out/transcript"
        record json inputs "$out/digests" json reports "$out/transcript" >"$out/actual"
        cold_result "$out" "$out/actual" >"$out/measured"
        pretty "$out/measured" >"$out/report"
        joint guard "$out/report" "$(label "$cases/cold.json" /pin)" >/dev/null
    fi
    if (( controls )); then
        for i in 0 1 2 3 4 5; do
            joint alter "$out/actual" "$i" >"$out/modified"
            project "$out/modified" /reports >"$out/changed-logs"
            joint select "$out/changed-logs" "$job/prior-digests" >"$out/changed-parents"
            save_record json inputs "$job/prior-digests" json reports "$out/changed-parents" >"$out/changed-parent"
            pretty "$out/modified" >"$out/changed"
            refusal loan cold_record "$out/plan" "$out/reference" "$out/changed" "$out/changed-parent"
        done
        echo 'Rejected six altered ledgers before checking the outer digest.'
    fi
    if [[ $destination ]]; then mkdir "$destination"; cp "$out/report" "$destination/report.json"; fi
    echo 'Matched all 516 sources and replay diagnostics.'
    exit
fi
[[ $stage == trace || $stage == order || $stage == frame ]] || fail 'Unknown stage'
[[ $combined && $nested && $rebase && $weights && ! $dispatch && $controls == 0 ]] || fail 'Supply --combined, --nested, --rebase and --weights'
loan_job
prepare_trace "$combined" "$nested" "$rebase" "$weights" "$stage"
out=$job/$stage
plan=$cases/$stage.json
echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) proof modules."
if [[ ! $archive ]]; then begin_proof "$out"; fi
if [[ $stage != trace ]]; then
    if [[ $archive ]]; then
        loan archive "$plan" "$out/inputs" "$archive/report.json" >/dev/null
        echo "Matched $stage proofs and inputs. No Lean execution."
        exit
    fi
    save_record json inputs "$out/inputs" json reports "$out/logs" lines assumptions "$out/assumptions" >"$out/report"
    loan record "$plan" "$out/inputs" "$out/report" >/dev/null
else
    if [[ $archive ]]; then
        joint guard "$archive/report.json" "$(label "$plan" /pin)" >/dev/null
        execution=$archive
    else
        [[ $(awk 'END {print NR}' "$out/assumptions") == 1 && $(<"$out/assumptions") == 'Audited '* ]] || exit 1
        cp "$out/vm" "$tree/LoanTraceExercise.lean"
        joint_lean "$tree" --run LoanTraceExercise.lean count "$(absolute "$combined/core.json")" >"$out/count.jsonl"
        joint_lean "$tree" --run LoanTraceExercise.lean nested "$(absolute "$nested/core.json")" >"$out/nested.jsonl"
        execution=$out
    fi
    check_compare "$trace" "$execution/count.jsonl" "$counter_trace" "$out/count"
    check_compare "$nested_trace" "$execution/nested.jsonl" "$(label "$cases/nested.json" /trace)" "$out/nested"
    record json count "$out/count.comparison" json nested "$out/nested.comparison" >"$out/comparison"
    record json count "$out/count.mutations" json nested "$out/nested.mutations" >"$out/mutations"
    record json inputs "$out/inputs" json comparison "$out/comparison" json mutations "$out/mutations" >"$out/expected"
    if [[ $archive ]]; then
        joint comparison "$out/expected" "$archive/report.json" >/dev/null
        echo 'Matched both proofs and 1,022 recorded comparisons. No Lean execution.'
        exit
    fi
    record json reports "$out/logs" lines assumptions "$out/assumptions" number execution_refusals_per_fixture 6 >"$out/measured"
    extend "$out/expected" "$out/measured" >"$out/record"
    pretty "$out/record" >"$out/report"
fi
mkdir "$destination"
if [[ $stage == trace ]]; then cp "$out/"{count,nested}.jsonl "$destination/"; fi
cp "$out/report" "$destination/report.json"
echo "Wrote $destination/report.json"
