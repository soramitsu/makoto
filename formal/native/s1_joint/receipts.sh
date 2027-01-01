#!/usr/bin/env bash
# The two releases share the same recognition proof. Materialize it
# once, then extend the exact parent set recorded by each receipt stage.
set -euo pipefail
# shellcheck source=recognition.sh
source "$(dirname "${BASH_SOURCE[0]}")/recognition.sh"

receipt_stage() {
    local key=$1 root=$2 prior=$3 out=$4 walk=Receipt
    cp "$prior" "$out/prior"
    case $key in
        combined)
            loan published27 "$root/nested/inventory.json" "$cases/Published.lean.in" >"$out/first"
            loan published29 "$root/canonical/release/inventory.json" "$cases/Published.lean.in" >"$out/second"
            record text LoanLoopsReceiptClaims27 "$out/first" text LoanLoopsReceiptClaims29 "$out/second" >"$out/generated" ;;
        caller)
            loan rows "$cases/rows.json" "$cases/Caller.lean.in" "$cases/Rows.lean.in" "$cases/Invoice.lean.in" >"$out/generated"
            [[ $(joint size "$out/generated" .) == 29 ]] || return 1 ;;
        issuance) walk=IssuanceWalk ;;
        *) cp "$job/empty" "$out/generated" ;;
    esac
    surface "$key" "$out/generated" >"$out/source"
    complete_projection "$out" "$(label "$cases/$key.json" /root)"
    proof_scripts "$key" "$out" "$walk"
    record json imports "$out/before" json proof "$out/modules" json scripts "$out/scripts" >"$out/checks"
    extend "$out/bindings" "$out/checks" >"$out/inputs"
}

loop_sources() {
    local root=$1 recognition=$2 out=$3 i file
    mkdir -p "$out/data"/{nested,canonical/release,edits}
    : >"$out/order"
    for i in 0 1; do
        file=${recognition_files[i]}
        cp "$root/$file" "$out/data/$file"
        joint guard "$out/data/$file" "$(label "$recognition/core" "/${file//\//~1}")" >/dev/null
        loan loop_edits "$out/data/$file" >"$out/$i.edits"
        joint edits "$out/data" "$out/$i.edits" "edits/$i-" >"$out/$i.hashes"
        cat "$out/data/edits/$i-order" >>"$out/order"
        rm "$out/data/edits/$i-order"
    done
    extend "$recognition/core" "$out/0.hashes" "$out/1.hashes" >"$out/core"
    record string recognize "$(label "$cases/recognize.json" /pin)" json core "$out/core" >"$out/bindings"
    receipt_stage loops "$root" "$recognition/all" "$out"
}

issuance_sources() {
    local root=$1 recognition=$2 out=$3
    joint ofudas "$root/nested/arith.ofuda" "$root/canonical/release/arith.ofuda" >"$out/labels"
    record string parent "$(label "$cases/recognize.json" /pin)" json production "$out/production" \
        json core "$recognition/core" json labels "$out/labels" digest prelude "$s1/../../Makoto/Prelude.lean" >"$out/bindings"
    receipt_stage issuance "$root" "$recognition/all" "$out"
}

sealed_issuance() {
    local out=$1 report=$2 field
    loan archive "$cases/issuance.json" "$out/inputs" "$report" >/dev/null
    local fields=()
    for field in inputs reports assumptions dependencies vm; do
        project "$report" "/$field" >"$out/saved-$field"
        fields+=(json "$field" "$out/saved-$field")
    done
    save_record "${fields[@]}" >"$out/saved"
    cmp "$report" "$out/saved"
}

emit_issuance() {
    local out=$1 dir=$2
    mkdir "$dir"
    "$S1_PACKAGE" incremental "$out/all" "$dir" >"$out/emitted"
    cp "$out/audit" "$dir/LoanRecognizeReleaseAudit.lean"
    cp "$out/scan" "$dir/LoanRecognizeReleaseWalk.lean"
    cp "$out/vm" "$dir/$(label "$cases/issuance.json" /main)"
}

prepare_receipts() {
    local root=$1 target=$2 packet=$3 key prior parent
    prepare_recognition "$root" recognize
    loan archive "$cases/recognize.json" "$job/recognize/inputs" "$root/recognize/report.json" >/dev/null
    if [[ $target != issuance ]]; then
        mkdir "$job/loops"
        loop_sources "$root" "$job/recognize" "$job/loops"
        if [[ $target == loops ]]; then return 0; fi
        loan archive "$cases/loops.json" "$job/loops/inputs" "$loops/report.json" >/dev/null
    fi
    mkdir "$job/issuance"
    issued_projection "$root" "$bundle/ownership" "$packet/observed.json.gz" "$job/issuance"
    issuance_sources "$root" "$job/recognize" "$job/issuance"
    if [[ $target == issuance ]]; then return 0; fi
    sealed_issuance "$job/issuance" "$packet/report.json"
    extend "$job/loops/all" "$job/issuance/source" >"$job/paired"
    prior=$job/paired
    record string loops "$(label "$cases/loops.json" /pin)" string release "$(label "$cases/issuance.json" /pin)" >"$job/link"
    for key in combined step caller borrower main; do
        mkdir "$job/$key"
        cp "$job/link" "$job/$key/bindings"
        receipt_stage "$key" "$root" "$prior" "$job/$key"
        if [[ $key == "$target" ]]; then return 0; fi
        parent=${!key}/report.json
        loan archive "$cases/$key.json" "$job/$key/inputs" "$parent" >/dev/null
        record digest "$key" "$parent" >"$job/link"
        prior=$job/$key/all
    done
    fail 'Unknown receipt stage'
}

run_receipts() {
    local key=$1 root=$2 out=$3 main path workers=$jobs
    case $key in
        loops|combined|step) workers=1 ;;
        issuance) [[ $(lean --version) == 'Lean (version 4.30.0,'* ]] || fail 'Expected Lean 4.30.0' ;;
    esac
    begin_proof "$out" "$workers"
    main=$(label "$cases/$key.json" /main)
    run_dependencies "$out" "$main"
    local args=(--run "$main")
    if [[ $key == loops ]]; then
        args+=("${recognition_files[@]}")
        while IFS= read -r path; do args+=("$path"); done <"$out/order"
        [[ ${#args[@]} == 34 ]] || { echo "expected 34 arguments for the loop receipts, found ${#args[@]}" >&2; exit 1; }
        cp -R "$out/data/." "$tree/"
    elif [[ $key == issuance ]]; then
        args+=("$s1/../../Makoto/Prelude.lean" "$root/nested" "$root/canonical/release"
            "$(label "$out/labels" /0)" "$(label "$out/labels" /1)")
    fi
    joint_lean "$tree" "${args[@]}" | tee "$out/executed"
    save_record json inputs "$out/inputs" json reports "$out/logs" lines assumptions "$out/assumptions" \
        lines dependencies "$out/dependencies" lines vm "$out/executed" >"$out/report"
    loan record "$cases/$key.json" "$out/inputs" "$out/report" >/dev/null
}
