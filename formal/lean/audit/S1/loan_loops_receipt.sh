#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/receipts.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_loops_receipt.sh --bundle DIR --dispatch DIR
       [--stage loops|issuance|combined|step|caller|borrower|main]
       (--work NEW [--checked DIR ...] [--jobs 1|2] | --archive DIR)
       [--loops DIR --release DIR [--combined DIR [--step DIR [--caller DIR [--borrower DIR]]]]]
       [--harness FILE | --observed FILE] [--emit NEW]
For issuance, use --harness or --observed with --work. Use --loops, --release
and each preceding stage for combined through main.
USAGE
}
jobs=1 stage=combined
destination='' archive='' bundle='' dispatch='' loops='' release='' combined='' step='' caller='' borrower=''
harness='' observed='' emit=''
loan_options 'bundle dispatch stage work archive checked jobs loops release combined step caller borrower harness observed emit' '' "$@"
proof_output
[[ $bundle && $dispatch ]] || fail 'Supply --bundle and --dispatch'
if [[ $stage == issuance ]]; then
    [[ ! $harness || ! $observed ]] || fail 'Choose one trace input'
    if [[ $archive ]]; then
        [[ ! $harness && ! $observed ]] || fail 'An archive supplies its own traces'
    else
        [[ $harness || $observed ]] || fail 'Use --harness or --observed with --work'
    fi
    if [[ $emit ]]; then require_new "$emit"; fi
else
    [[ ! $harness && ! $observed && ! $emit ]] || fail 'Trace and emission options require --stage issuance'
fi
case $stage in
    loops|issuance)
        [[ ! $loops && ! $release && ! $combined && ! $step && ! $caller && ! $borrower ]] ||
            fail 'This stage takes only recognition inputs' ;;
    combined|step|caller|borrower|main)
        [[ $loops && $release ]] || fail 'Supply --loops and --release'
        need=1
        for key in combined step caller borrower; do
            if [[ $stage == "$key" ]]; then need=0; fi
            if (( need )); then
                [[ ${!key} ]] || fail "Missing --$key for $stage"
            else
                [[ ! ${!key} ]] || fail "Unexpected --$key for $stage"
            fi
        done ;;
    *) fail 'Unknown receipt stage' ;;
esac
dispatch=$(cd "$dispatch" && pwd -P)
loan_job
packet=$release
if [[ $stage == issuance ]]; then
    packet=${archive:-$destination}
    if [[ ! $archive ]]; then
        mkdir "$packet"
        if [[ $harness ]]; then
            observer_init
            capture "$dispatch/canonical/release" "$harness" 0 29 "$packet/observed.json.gz"
        else
            publish "$observed" "$packet/observed.json.gz"
        fi
    fi
fi
prepare_receipts "$dispatch" "$stage" "$packet"
out=$job/$stage
echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) $stage modules."
if [[ $emit ]]; then emit_issuance "$out" "$emit"; fi
if [[ $archive ]]; then
    if [[ $stage == issuance ]]; then
        sealed_issuance "$out" "$archive/report.json"
    else
        loan archive "$cases/$stage.json" "$out/inputs" "$archive/report.json" >/dev/null
    fi
    echo "Matched $stage proof inputs and recorded checks. No Lean execution."
    exit
fi
if [[ $stage != issuance ]]; then tree=$(absolute "$destination"); fi
run_receipts "$stage" "$dispatch" "$out"
publish "$out/report" "$destination/report.json"
echo "Wrote $destination/report.json"
