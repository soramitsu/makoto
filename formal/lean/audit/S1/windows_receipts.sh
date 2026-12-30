#!/bin/sh
# Replay every public receipt against the observed table and against
# Core alone. Use the same archive bytes for both checks.
# Requires an already checked task-levels tree and the matching input set.
set -eu
set -f
usage() {
    echo 'Usage: sh windows_receipts.sh --work NEW --inputs DIR --reviewed DIR --provider DIR --checked TASK_LEVELS'
}
fail() { echo "$*" >&2; exit 2; }
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
work='' inputs='' reviewed='' provider='' checked=''
while [ "$#" -gt 0 ]; do
    case "$1" in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --inputs) inputs=$(absolute "$2");;
        --reviewed) reviewed=$(absolute "$2");;
        --provider) provider=$(absolute "$2");;
        --checked) checked=$(absolute "$2");;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$inputs" ] && [ -n "$reviewed" ] &&
    [ -n "$provider" ] && [ -n "$checked" ] || { usage >&2; exit 2; }
here=$(absolute "$(dirname "$0")")
[ ! -e "$work" ] || fail 'expected a new work directory'
mkdir "$work"
work=$(absolute "$work")
if [ -z "${S1_CONTRACTS:-}" ]; then
    S1_CONTRACTS=$(sh "$here/service_build.sh" s1_contracts "$work")
fi
probes='HostMixedReceiptProbe HostFlowDynamicIndependentProbe'
for probe in $probes; do
    cp "$here/$probe.lean" "$work/$probe.lean"
    cp "$here/$probe.expected" "$work/$probe.expected"
done
modules='HostMixedPrintedObserver HostMixedPrintedRead DataPackageFiles
    HostMixedReceiptRows HostMixedReceiptLengths HostMixedReceiptProjection
    HostMixedReceiptBounds HostMixedReceiptReplay HostMixedReceiptSource
    HostMixedReceiptSequence HostMixedReceiptExtension
    HostMixedReceiptValues HostMixedReceiptTests HostMixedReceiptLogic
    HostMixedReceiptWindow HostMixedReceiptFacts HostMixedReceiptOption HostMixedReceiptSingleton
    HostMixedReceiptRemainder HostMixedReceiptCombined
    HostMixedReceiptOperands HostMixedReceiptStore HostMixedReceiptChains
    HostMixedReceiptResolve HostMixedReceiptWords HostMixedReceiptMidpoint HostMixedReceiptLimits
    HostMixedReceiptEquality HostMixedReceiptLearn HostMixedReceiptConsequence HostMixedReceiptChoices
    HostMixedReceiptSplice HostMixedReceiptAgreement
    HostMixedReceiptOrder HostMixedReceiptSchedule HostMixedReceiptReordered
    HostMixedReceiptModeled HostMixedReceiptCatalog HostMixedReceiptExamples
    HostMixedReceiptSorted HostMixedReceiptEcho HostMixedReceiptGrounded
    HostMixedReceiptPriority HostMixedReceiptWeighted HostMixedReceiptAliases
    HostMixedReceiptEquations HostMixedReceiptExpansion HostMixedReceiptQuotient
    HostMixedReceiptPorts HostMixedReceiptSelected HostMixedReceiptTree HostMixedReceiptTail
    HostMixedReceiptService HostMixedReceiptTestsAlias HostMixedReceiptContextual
    HostMixedReceiptClassified
    HostMixedReceiptBatches HostMixedReceiptSampleBounds HostMixedReceiptSampleExtension
    HostMixedReceiptSampleReceipts HostMixedReceiptCredit HostMixedReceiptReadings
    HostMixedReceiptReadFacts HostMixedReceiptWindowed HostMixedReceiptNamed
    HostMixedReceiptRoutes HostMixedReceiptBranches HostMixedReceiptServiceBranches
    HostMixedReceiptMisc HostMixedReceiptLayout HostMixedReceiptPiece
    HostMixedReceiptFresh HostMixedReceiptObserved HostMixedReceiptFields
    HostMixedReceiptComponents HostMixedReceiptBranchType HostMixedReceiptBranchFacts
    HostMixedReceiptBranchPlan HostMixedReceiptBranchChoice HostMixedReceiptDigitValues
    HostMixedReceiptDigitReads HostMixedReceiptDigits HostMixedReceiptPublic
    HostMixedReceiptBind HostMixedReceiptUniversal HostMixedReceiptInstances
    HostMixedReceiptReadType HostMixedReceiptIndexedFacts HostMixedReceiptReadPlan
    HostMixedReceiptIndexed HostMixedReceiptAbsent HostMixedReceiptAbsentMark
    HostMixedReceiptReopen HostMixedReceiptAbsence HostMixedReceiptLookupAnswer
    HostMixedReceiptLookupVars HostMixedReceiptLookupRead HostMixedReceiptLookupRows
    HostMixedReceiptLookupPlan HostMixedReceiptLookup HostMixedReceiptOrderedReads
    HostMixedReceiptDivision HostMixedReceiptDivisionPlan HostMixedReceiptOrderedPlan
    HostMixedReceiptOrderedReplay HostMixedReceiptByteColumns HostMixedReceiptFillReads
    HostMixedReceiptSavedBytes HostMixedReceiptFillWindow HostMixedReceiptByteReplay
    HostMixedReceiptTruncatingRows HostMixedReceiptPrefixRows HostMixedReceiptTransferRows
    HostMixedReceiptContextPlan HostMixedReceiptEchoCalls HostMixedReceiptEchoLoops
    HostMixedReceiptEchoPlan HostMixedReceiptComplete
    HostMixedReceiptTable HostMixedReceiptRegular HostMixedReceiptByLabel
    HostMixedReceiptPosition HostMixedReceiptPublicBodies HostMixedReceiptServices
    HostMixedReceiptListener
    HostFlowDynamicPlan HostFlowDynamicPartition HostFlowDynamicDiscover
    HostFlowDynamicGenerated HostFlowDynamicGeneratedReceipt HostFlowDynamicClaim
    HostFlowDynamicIndependent HostFlowDynamicTablePass HostFlowDynamicPortable
    HostFlowDynamicPaid HostFlowDynamicSelected HostFlowDynamicZero
    HostMixedCursorRuntime HostMixedShutdownJointRestartRuntime
    HostMixedShutdownJointRestartSource HostMixedShutdownJointRestartCore'
check_sources() {
    for module in $modules; do
        cmp "$here/$module.lean" "$checked/$module.lean"
        [ -f "$checked/$module.olean" ] || fail "missing checked $module"
    done
    for probe in $probes; do
        cmp "$here/$probe.lean" "$work/$probe.lean"
        cmp "$here/$probe.expected" "$work/$probe.expected"
    done
}
check_sources
mkdir "$work/inputs" "$work/receipts"
packages='files tls codec crypto divrem echo fill gate ledger mask octet pair search transfer workspace'
stage() {
    case "$2" in crypto|tls) archive=$provider/$2.zip;; *) archive=$reviewed/$2.zip;; esac
    "$S1_CONTRACTS" "$1-ordered" "$2" "$work/inputs/$2.json" "$work/inputs/$2.ukehi" \
        "$archive" "$work/receipts/$2" >"$work/$2.$1"
    if [ "$1" = stage ] && [ ! -f "$work/build" ]; then cp "$work/$2.$1" "$work/build"; fi
    cmp "$work/$2.$1" "$work/build"
}
for package in $packages; do
    mkdir "$work/receipts/$package"
    cp "$inputs/$package.json" "$inputs/$package.ukehi" "$work/inputs/"
    stage stage "$package"
done
(
    cd "$work"
    ulimit -s "$(ulimit -H -s)"
    export LEAN_PATH="$checked" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run HostMixedReceiptProbe.lean \
        inputs receipts $packages >results
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run HostFlowDynamicIndependentProbe.lean \
        inputs receipts $packages >independent.results
)
for package in $packages; do
    cmp "$inputs/$package.json" "$work/inputs/$package.json"
    cmp "$inputs/$package.ukehi" "$work/inputs/$package.ukehi"
    stage verify "$package"
done
check_sources
cmp "$work/HostMixedReceiptProbe.expected" "$work/results"
cmp "$work/HostFlowDynamicIndependentProbe.expected" "$work/independent.results"
tail -n 1 "$work/results"
