#!/usr/bin/env bash
# The stage hosts handle files, process execution and cache reuse. All
# source projections, mutations and report comparisons run in Makoto.
set -euo pipefail
# shellcheck source=host.sh
source "$(dirname "${BASH_SOURCE[0]}")/host.sh"

loan_init() {
    joint_init
    cases=$s1/loan_cases
    observer=$s1/nested_loan/observer
    rebase_plan=$native/s1_joint/templates/rebase.json
    if [[ -z ${S1_LOAN_DRIVER:-} ]]; then
        mkdir "$job/loan"
        sh "$cases/build.sh" "$job/loan"
        S1_LOAN_DRIVER=$job/loan/target/debug/s1_loan_cases
    fi
    if [[ -z ${S1_OPEN_DRIVER:-} ]]; then
        mkdir "$job/open"
        sh "$s1/open_cases/build.sh" "$job/open"
        S1_OPEN_DRIVER=$job/open/target/debug/s1_open_cases
    fi
    RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build receipt_identity)}
    export S1_LOAN_DRIVER S1_OPEN_DRIVER RECEIPT_IDENTITY
    printf '{}' >"$job/empty"
}

observer_init() {
    S1_LOAN_OBSERVER=${S1_LOAN_OBSERVER:-$(build s1_loans)}
    S1_BORROW=${S1_BORROW:-$(build s1_borrow)}
    S1_DATA=${S1_DATA:-$(build s1_data)}
    SCALAR_SOURCES=${SCALAR_SOURCES:-$(build scalar_sources)}
    KERNEL_CASES=${KERNEL_CASES:-$(build kernel_cases)}
    export S1_LOAN_OBSERVER S1_BORROW S1_DATA SCALAR_SOURCES KERNEL_CASES
}

joint() { "$S1_JOINT" "$@"; }
loan() { "$S1_LOAN_DRIVER" "$@"; }
record() { joint record "$@" --; }
project() { joint value "$1" "$2"; }
label() { joint string "$1" "$2"; }
digest_map() { "$S1_PACKAGE" digests "$1"; }
closure() {
    local map=$1
    shift
    printf '%s\n' "$@" >"$job/roots.request"
    "$S1_PACKAGE" closure "$map" "$job/roots.request" >"$job/closure.list"
    joint subset "$map" "$job/closure.list"
}
extend() {
    local first=$1 second=$2
    shift 2
    joint extend "$first" "$second" >"$job/union.tmp"
    while (( $# )); do
        joint extend "$job/union.tmp" "$1" >"$job/combined.tmp"
        mv "$job/combined.tmp" "$job/union.tmp"
        shift
    done
    cat "$job/union.tmp"
}
surface() { joint surface "$s1" "$cases/$1.json" "${2:-$job/empty}"; }
theorems() { loan "$1" "$cases/$1.json" "$cases/Audit.lean.in"; }

release_record() {
    local folder=$1 profile=$2 fixture pin
    case $profile in
        24) fixture=LoanCounter.mkt; pin=counter ;;
        27) fixture=$(label "$cases/nested.json" /fixture); pin=$(label "$cases/nested.json" /archive) ;;
        *) return 2 ;;
    esac
    bash "$s1/open_cases/host.sh" identity "$folder" "$s1/$fixture" "$profile" "$pin"
}

# A refusal must be a normal error from the designated checker.
refusal() {
    local code=0
    "$@" >"$job/rejected" 2>"$job/error" || code=$?
    if [[ $code != 1 || -s $job/rejected || ! -s $job/error ]]; then
        echo "Unexpected mutation result ($code): $*" >&2
        return 1
    fi
}

rotate_prefix() {
    local path=$1 owner=$2 compressed=$3 out=$4 k
    cp "$s1/nested_loan/Definitions.lean.inc" "$out/definitions"
    "$S1_BORROW" expand "$owner/certificate/observed/Index1/observed.json.gz" >"$out/initial"
    "$S1_BORROW" expand "$compressed" >"$out/observed"
    joint rotate "$out" "$observer/observations.json" "$owner" "$path" >"$out/traces"
    for ((k=0;k<16;k++)); do
        "$S1_LOAN_OBSERVER" observe row "$out/$k.packet" "$out/$k.receipt" >/dev/null
    done
    for k in 8 9; do
        "$SCALAR_SOURCES" --field-observe "$out/$k.trace" "$out/$k.goal" "$out/manifest" \
            "$out/$k.receipt" "$out/definitions" "$((k-8))" >"$out/$k.projected"
    done
    "$S1_BORROW" assemble "$out" >"$out/assembled"
    for ((k=0;k<18;k++)); do
        "$KERNEL_CASES" matrix "$out/$k.matrix" >"$out/$k.actual"
        "$S1_DATA" observation "$out/$k.expected" "$out/$k.actual" >/dev/null
    done
    joint rotation "$out" "$observer/observations.json" >"$out/report"
    "$S1_BORROW" config "$observer" >"$out/config"
    "$S1_BORROW" link-config "$observer" >"$out/link-config"
}

rotate_controls() {
    local out=$1
    joint rotation-controls "$out" >"$out/controls"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/0.packet" "$out/stale-base"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/changed-claim" "$out/7.receipt"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/7.packet" "$out/changed-weight"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/changed-sign" "$out/7.receipt"
    refusal "$S1_DATA" observation "$out/changed-call" "$out/7.actual"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/8.packet" "$out/wrong-profile"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/9.packet" "$out/wrong-preparation"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/11.packet" "$out/wrong-selector"
    refusal "$S1_LOAN_OBSERVER" observe row "$out/15.packet" "$out/wrong-file"
}

rotate_files() {
    local path=$1 out=$2
    shift 2
    for mode in "$@"; do
        "$S1_LOAN_OBSERVER" rebase "$mode" "$out" "$observer/templates" "$path/arith.evidence" >"$out/$mode.proof"
    done
}

rebase_extension() {
    local folder=$1 owner=$2 compressed=$3 out=$4
    rotate_prefix "$folder" "$owner" "$compressed" "$out"
    rotate_controls "$out"
    joint rotation-inputs "$out" "$folder" >"$out/production"
    cp "$rebase_plan" "$out/hints"
    rotate_files "$folder" "$out" files suffix ledger inputs tags goals hashes
    record text LoanRebaseFiles "$out/files.proof" text LoanRebaseSuffix "$out/suffix.proof" \
        text LoanRebaseLedger "$out/ledger.proof" text LoanRebaseInputs "$out/inputs.proof" >"$out/fixed"
    extend "$out/fixed" "$out/tags.proof" "$out/goals.proof" "$out/hashes.proof" >"$out/generated"
    joint surface "$s1" "$rebase_plan" "$out/generated" >"$out/source"
    joint words "$rebase_plan" /modules >"$out/modules"
    joint words "$rebase_plan" /targets >"$out/targets"
    printf LoanRebaseBound >"$out/imports"
    "$S1_CALLS" theorems "$out/imports" "$out/modules" "$out/targets" >"$out/audit"
}

rebase_projection() {
    local out=$1 borrowed=$2
    closure "$borrowed" BorrowCertPosition BorrowCertBound1 >"$out/prior"
    extend "$out/prior" "$out/source" >"$out/all"
    closure "$out/all" LoanRebaseBound >"$out/reachable"
    cmp "$out/all" "$out/reachable"
    simple_inputs "$out"
}

simple_inputs() {
    local out=$1
    digest_map "$out/prior" >"$out/prior-digests"
    digest_map "$out/source" >"$out/source-digests"
    record json prior "$out/prior-digests" json extension "$out/source-digests" \
        json production "$out/production" digest audit "$out/audit" >"$out/inputs"
}

# Native projections over scalar receipts use the archived independent
# Count traces only as references. Never replace the released weights.
project_scalar() {
    local root=$1 samples=$2 traces=$3
    loan project "$root/arith.ofuda" "$root/inventory.json" "$root/definitions.txt" \
        "$traces" "$root/arith.evidence" "$cases/WeightRow.lean.in" "$samples"
}

weight_extension() {
    local folder=$1 bundle=$2 compressed=$3 out=$4 k
    "$S1_BORROW" expand "$compressed" >"$out/traces"
    mkdir "$out/Count"
    for ((k=0;k<8;k++)); do cp "$bundle/mixed/Count/trace$k.json" "$out/Count/$k.json"; done
    "$S1_BORROW" array "$out/Count" 8 >"$out/reference"
    project_scalar "$folder" "$out/reference" "$out/traces" >"$out/projected"
    joint weights-controls "$out" "$out/traces" >"$out/refused"
    for ((k=0;k<10;k++)); do refusal project_scalar "$folder" "$out/reference" "$out/$k.mutant"; done
    joint guard "$out/traces" "$(label "$cases/weights.json" /trace)" >/dev/null
    joint weights-modules "$out" "$out/projected" >"$out/generated"
    surface weights "$out/generated" >"$out/source"
    theorems weights >"$out/audit"
    loan walk "$cases/weights.json" "$cases/Weights.lean.in" >>"$out/audit"
    record json release "$out/release" digest traces "$out/traces" \
        string harness "$(label "$observer/observations.json" /harness)" json rows "$out/rows" \
        json summary "$out/summary" json refused "$out/refused" number kernel_refusals 12 \
        number kernel_erasure_control 1 >"$out/production"
}

claims_source() {
    local folder=$1 bundle=$2 out=$3 kept omitted
    project "$folder/inventory.json" . >"$out/inventory"
    project "$bundle/ownership/s1/nested-indices/Index1.inventory.json" . >"$out/first"
    loan goals "$out/inventory" "$bundle/mixed/Count/inventory.json" "$cases/Claims.lean.in" "$out/first" >"$out/claims"
    read -r kept omitted <"$out/claims"
    tail -n +2 "$out/claims" >"$out/text"
    record number borrowed 16 number arithmetic 8 number retained "$kept" number dropped "$omitted" \
        number controls 7 >"$out/counts"
    record text LoanCounterGoals "$s1/LoanCounterGoals.lean" text LoanCounterClaims "$out/text" >"$out/source"
}

weight_projection() {
    local out=$1 borrowed=$2 prefix=$3 claims=$4
    extend "$borrowed" "$prefix/source" "$claims/source" "$out/source" >"$out/all"
    closure "$out/all" LoanWeightsExecution LoanWeightsControls >"$out/reachable"
    joint prior "$out/reachable" "$out/source" >"$out/prior"
    simple_inputs "$out"
}

stack_extension() {
    local key=$1 parents=$2 out=$3 name controls
    surface "$key" >"$out/source"
    loan "$key" "$cases/$key.json" "$cases/Audit.lean.in" "$cases/Stack.lean.in" >"$out/audit"
    name=$(label "$cases/$key.json" /exercise)
    controls=$(label "$cases/$key.json" /controls)
    cp "$s1/$name.lean" "$out/vm"
    record text "$name" "$out/vm" >"$out/extra"
    extend "$parents" "$out/source" "$out/extra" >"$out/all"
    closure "$out/all" "$name" "$controls" >"$out/reachable"
    joint prior "$out/reachable" "$out/extra" >"$out/used"
    joint prior "$out/used" "$out/source" >"$out/prior"
}

stack_projection() {
    local key=$1 base=$2 out=$3
    extend "$base/parents" "$base/source" "$base/rebase/source" "$base/weights/source" \
        "$base/claims/source" >"$base/stack"
    if [[ $key == inner ]]; then
        mkdir "$base/vacancy"
        stack_extension vacancy "$base/stack" "$base/vacancy"
        stack_extension inner "$base/vacancy/used" "$out"
    else
        stack_extension vacancy "$base/stack" "$out"
    fi
    digest_map "$out/prior" >"$out/prior-digests"
    digest_map "$out/source" >"$out/source-digests"
    record digest audit "$out/audit" digest exercise "$out/vm" >"$out/scripts"
    record json prior "$out/prior-digests" json extension "$out/source-digests" json extra "$out/scripts" \
        json release "$base/release" json scalar "$base/weights/summary" \
        number controls "$(project "$cases/$key.json" /count)" >"$out/inputs"
}

literal() { loan literal "$1/inventory.json" "$cases/Literal.lean.in" "$cases/Item.lean.in"; }

execution_projection() {
    local key=$1 base=$2 nested=$3 out=$4 main
    extend "$base/prior" "$base/source" >"$out/all"
    closure "$out/all" LoanMachineSuspend >"$out/first"
    surface direct >"$out/direct"
    surface control >"$out/control"
    case $key in
        direct) cp "$out/first" "$out/prior"; cp "$out/direct" "$out/source" ;;
        control) extend "$out/first" "$out/direct" >"$out/prior"; cp "$out/control" "$out/source" ;;
        nested)
            extend "$out/first" "$out/direct" "$out/control" >"$out/prior"
            loan sample "$nested/core.json" "$cases/Nested.lean.in" >"$out/sample"
            record text LoanControlNested "$out/sample" >"$out/generated"
            surface nested "$out/generated" >"$out/source" ;;
        *) return 2 ;;
    esac
    theorems "$key" >"$out/audit"
    main=$(label "$cases/$key.json" /main)
    cp "$s1/$main" "$out/vm"
}

final_projection() {
    local base=$1 folder=$2 out=$3
    surface direct >"$out/direct"
    literal "$folder" >"$out/literal"
    record text LoanCounterLiteral "$out/literal" >"$out/generated"
    surface final "$out/generated" >"$out/source"
    extend "$base/parents" "$base/source" "$base/claims/source" "$base/rebase/source" \
        "$base/weights/source" "$out/direct" "$out/source" >"$out/all"
    closure "$out/all" LoanCounterFinal >"$out/reachable"
    joint prior "$out/reachable" "$out/source" >"$out/prior"
    loan final "$cases/final.json" "$cases/Audit.lean.in" "$cases/Final.lean.in" >"$out/audit"
}

# The suffix reads goals from the inventory and evidence from released
# files. Neither the proof tables nor the cut witnesses are replay inputs.
receipt_projection() {
    local folder=$1 owner=$2 compressed=$3 parents=$4 out=$5
    rotate_prefix "$folder" "$owner" "$compressed" "$out"
    rotate_files "$folder" "$out" files suffix
    loan issued "$folder/arith.ofuda" "$folder/inventory.json" "$folder/definitions.txt" "$out/observed" \
        "$folder/arith.evidence" "$cases/ReceiptReplay.lean.in" "$cases/ReceiptRow.lean.in" >"$out/issued"
    label "$out/issued" /0 >"$out/replay"
    project "$out/issued" /1 >"$out/scalar"
    record digest observed "$compressed" json scalar "$out/scalar" >"$out/actual"
    extend "$out/report" "$out/actual" >"$out/production"
    loan specialize "$out/files.proof" >"$out/files"
    loan specialize "$out/suffix.proof" >"$out/suffix"
    loan literal_suffix "$folder/inventory.json" "$cases/ReceiptClaims.lean.in" >"$out/claims"
    record text LoanNestedFiles "$out/files" text LoanNestedSuffix "$out/suffix" \
        text LoanNestedClaims "$out/claims" text LoanNestedReplay "$out/replay" >"$out/source"
    surface receipts "$out/source" >"$out/checked"
    cmp "$out/source" "$out/checked"
    record text LoanRebase "$s1/LoanRebase.lean" text LoanWeights "$s1/LoanWeights.lean" \
        text LoanWeightsSound "$s1/LoanWeightsSound.lean" text LoanCounterGoals "$s1/LoanCounterGoals.lean" >"$out/extra"
    extend "$parents" "$out/extra" "$out/source" >"$out/all"
    closure "$out/all" LoanNestedFiles LoanNestedSuffix LoanNestedClaims LoanNestedReplay >"$out/reachable"
    joint prior "$out/reachable" "$out/source" >"$out/prior"
    theorems receipts >"$out/audit"
    digest_map "$out/prior" >"$out/before"
    digest_map "$out/source" >"$out/modules"
    record json production "$out/production" json prior "$out/before" json modules "$out/modules" \
        digest audit "$out/audit" >"$out/inputs"
}

suffix_fragments() {
    local folder=$1 out=$2 variant=$3 config key i
    case $variant in
        27) config=$cases/binding.json; key=last ;;
        29) config=$cases/issuance.json; key=core3 ;;
        *) return 2 ;;
    esac
    joint hints "$rebase_plan" "$config" "$key" >"$out/hints"
    rotate_files "$folder" "$out" ledger inputs tags goals hashes
    joint requests "$out" "$config" "$variant" >"$out/positions"
    while read -r i; do
        "$S1_LOAN_OBSERVER" link split "$out/link-config" "$out/$i.split" >"$out/$i.part"
    done <"$out/positions"
    if [[ $variant == 27 ]]; then
        record text LoanRebaseLedger "$out/ledger.proof" text LoanRebaseInputs "$out/inputs.proof" \
            text LoanRebaseBound "$s1/LoanRebaseBound.lean" >"$out/fixed"
        extend "$out/fixed" "$out/hashes.proof" "$out/tags.proof" "$out/goals.proof" >"$out/fragments"
    else
        record text LoanRebaseFiles "$out/files.proof" text LoanRebaseSuffix "$out/suffix.proof" \
            text LoanRebaseInputs "$out/inputs.proof" >"$out/fixed"
        extend "$out/fixed" "$out/hashes.proof" "$out/tags.proof" >"$out/fragments"
    fi
    joint fragments "$out" "$config" "$variant" >"$out/packet"
}

binding_projection() {
    local folder=$1 parents=$2 nested=$3 receipt=$4 out=$5
    suffix_fragments "$folder" "$receipt" 27
    loan bind "$cases/binding.json" "$receipt/packet" "$s1/LoanRebase.lean" >"$out/bound"
    record text LoanNestedFinal "$s1/LoanNestedFinal.lean" >"$out/final"
    extend "$receipt/source" "$out/bound" "$out/final" >"$out/source"
    surface binding "$out/source" >"$out/checked"
    cmp "$out/source" "$out/checked"
    record text LoanRebaseChain "$s1/LoanRebaseChain.lean" >"$out/chain"
    joint merge "$parents" "$out/chain" >"$out/first"
    joint merge "$out/first" "$nested/prior" >"$out/second"
    joint merge "$out/second" "$nested/source" >"$out/third"
    joint merge "$out/third" "$receipt/prior" >"$out/base"
    extend "$out/base" "$out/source" >"$out/all"
    closure "$out/all" LoanNestedFinal >"$out/reachable"
    joint prior "$out/reachable" "$out/source" >"$out/prior"
    theorems binding >"$out/audit"
}

active() {
    loan "support$1" "$cases/support.json" "$2" "$cases/Active.lean.in" "$cases/Justify.lean.in"
}

issued_projection() {
    local root=$1 owner=$2 observed=$3 out=$4
    local folder=$root/canonical/release
    rotate_prefix "$folder" "$owner" "$observed" "$out"
    [[ $(joint size "$out/observed" .) == 29 ]] || { echo 'expected 29 observed steps' >&2; exit 1; }
    joint guard "$out/observed" "$(label "$cases/issuance.json" /observed)" >/dev/null
    rotate_files "$folder" "$out" files suffix
    suffix_fragments "$folder" "$out" 29
    loan issue "$cases/issuance.json" "$out/packet" "$folder/inventory.json" \
        "$root/nested/inventory.json" "$cases/SharedGoal.lean.in" >"$out/basic"
    loan issued29 "$folder/arith.ofuda" "$folder/inventory.json" "$folder/definitions.txt" "$out/observed" \
        "$folder/arith.evidence" "$cases/ReleaseRun.lean.in" >"$out/issued"
    project "$out/issued" /0 >"$out/runs"
    project "$out/issued" /1 >"$out/scalar"
    active 29 "$out/observed" >"$out/active"
    [[ $(joint size "$out/runs" .) == 13 && $(joint size "$out/active" .) == 13 ]] || { echo 'expected 13 runs and 13 active modules' >&2; exit 1; }
    joint suffix LoanRecognizeReleaseRun "$out/runs" >"$out/execution"
    joint suffix LoanRecognizeReleaseProof "$out/active" >"$out/claims"
    extend "$out/basic" "$out/execution" "$out/claims" >"$out/generated"
    record digest all_traces "$out/observed" json scalar "$out/scalar" >"$out/summary"
    extend "$out/report" "$out/summary" >"$out/production"
}
