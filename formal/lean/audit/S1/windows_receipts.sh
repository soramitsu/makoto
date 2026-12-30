#!/bin/sh
# Replay every public receipt against the observed table and against
# Core alone. Use the same archive bytes for both checks.
# Requires an already checked task-levels tree and the matching input set.
set -eu
set -f
usage() {
    echo 'Usage: sh windows_receipts.sh [--paired] --work NEW --inputs DIR --reviewed DIR --provider DIR --checked TASK_LEVELS'
    echo '       sh windows_receipts.sh --core-only --work NEW --inputs DIR --checked TASK_LEVELS'
    echo '       sh windows_receipts.sh --stage-pair --work NEW --reviewed DIR --provider DIR'
}
fail() { echo "$*" >&2; exit 2; }
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
paired=no
work='' inputs='' reviewed='' provider='' checked=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0;;
        --paired|--stage-pair|--core-only)
            [ "$paired" = no ] || fail 'choose one replay mode'
            case "$1" in
                --paired) paired=yes;;
                --core-only) paired=core;;
                --stage-pair) paired=stage;;
            esac
            shift
            continue;;
    esac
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
[ -n "$work" ] || { usage >&2; exit 2; }
if [ "$paired" = core ]; then
    [ -z "$reviewed$provider" ] || fail 'Core replay takes no release archives'
else
    [ -n "$reviewed" ] && [ -n "$provider" ] || { usage >&2; exit 2; }
fi
if [ "$paired" = stage ]; then
    [ -z "$inputs$checked" ] || fail 'staging regenerates its own inputs'
else
    [ -n "$inputs" ] && [ -n "$checked" ] || { usage >&2; exit 2; }
fi
here=$(absolute "$(dirname "$0")")
[ ! -e "$work" ] || fail 'expected a new work directory'
mkdir "$work"
work=$(absolute "$work")
if [ "$paired" != core ] && [ -z "${S1_CONTRACTS:-}" ]; then
    S1_CONTRACTS=$(sh "$here/service_build.sh" s1_contracts "$work")
fi
packages='files tls codec crypto divrem echo fill gate ledger mask octet pair search transfer workspace'
if [ "$paired" != no ]; then
    stage_pair() {
        for arch in x86_64 aarch64; do
            dir=$work/$arch
            if [ "$1" = stage ]; then mkdir "$dir"; fi
            for package in $packages; do
                case "$package" in crypto|tls) source=$provider;; *) source=$reviewed;; esac
                if [ "$1" = stage ]; then mkdir "$dir/$package"; fi
                "$S1_CONTRACTS" "$1-core" "$package" "$work/inputs/$package.json" \
                    "$source/$arch/$package.zip" "$dir/$package" >"$dir/$package.$1"
                if [ "$1" = stage ] && [ ! -f "$dir/build" ]; then
                    grep -Eq "^\\[\"${arch}-pc-windows-msvc\",\"sha256:[0-9a-f]{64}\"\\]$" \
                        "$dir/$package.$1" || fail "unexpected release identity for $arch"
                    cp "$dir/$package.$1" "$dir/build"
                fi
                cmp "$dir/$package.$1" "$dir/build"
            done
        done
    }
    if [ "$paired" = stage ]; then
        root=$(absolute "$here/../../../..")
        if [ -z "${S1_COMPARISON:-}" ]; then
            S1_COMPARISON=$(sh "$here/service_build.sh" s1_comparison "$work")
        fi
        export S1_COMPARISON
        compiler=${MAKOTOC:-$root/target/release/makotoc}
        compiler=$(command -v "$compiler") || fail 'could not locate makotoc'
        case "$compiler" in /*) ;; *) compiler=$PWD/$compiler;; esac
        sh "$root/formal/native/s1_comparison/services.sh" "$work/services"
        mkdir "$work/inputs"
        for package in $packages; do
            case "$package" in
                mask|divrem|search|transfer|codec|fill|ledger) base=$root/examples;;
                gate|files|echo|crypto|tls) base=$work/services;;
                *) base=$root/formal/native/windows/fixtures;;
            esac
            (cd "$base/$package" && KAMOTSU_EVIDENCE_CACHE=off PATH='' \
                "$compiler" emit-core "$PWD" </dev/null) >"$work/raw"
            "$S1_COMPARISON" core "$work/raw" >"$work/inputs/$package.json"
        done
        stage_pair stage
        stage_pair verify
        echo "Staged and rechecked 15 Windows archives per target for paired replay."
        exit 0
    fi
    # The same trusted task-levels tree supplies the generated Echo claims
    # and the package definitions. Reconstruct the import graph from this
    # checkout and compare every other source before using its checked object.
    if [ -z "${S1_PACKAGE:-}" ]; then
        S1_PACKAGE=$(sh "$here/service_build.sh" s1_package "$work")
    fi
    tree=$work/lean
    mkdir -p "$tree/MakotoPkg" "$work/inputs"
    cp "$checked/MakotoPkg/Defs.lean" "$tree/MakotoPkg/"
    for family in Echo EchoFrame EchoShift; do
        case "$family" in
            Echo) suffixes='0 5 10 15 20 25 30 35'; claims=EchoRow;;
            EchoFrame) suffixes='0 5 10 15 20 25 30'; claims=EchoFrame;;
            EchoShift) suffixes='0 5 10 15 20 25'; claims=EchoShift;;
        esac
        for i in $suffixes; do cp "$checked/${family}Rows$i.lean" "$tree/"; done
        for suffix in Claims Meanings; do cp "$checked/$claims$suffix.lean" "$tree/"; done
        if [ "$family" = Echo ]; then family=EchoRows; fi
        cp "$checked/${family}Checked.lean" "$tree/"
    done
    if [ "$paired" = core ]; then
        printf '%s\n' WindowsSourceExecutionChecks >"$work/roots"
        probe=DataCarrierRoutesProbe
    else
        printf '%s\n' HostFuelWindows WindowsSourceExecutionChecks HostTypedHeightTransfer >"$work/roots"
        probe=HostMixedShutdownWindowsProbe
    fi
    "$S1_PACKAGE" layers "$work/roots" "$here" "$tree" >"$work/layers"
    bash "$here/../../../native/s1_package/reuse.sh" "$tree" "$work/layers" "$checked"
    cp "$here/$probe.lean" "$here/$probe.expected" "$work/"
    for package in $packages; do cp "$inputs/$package.json" "$work/inputs/"; done
    if [ "$paired" = core ]; then
        set -- inputs
        results=core.results
    else
        cp "$here/../../Makoto/Prelude.lean" "$work/Prelude.lean"
        stage_pair stage
        set -- inputs x86_64 aarch64 --prelude Prelude.lean
        results=paired.results
    fi
    (
        cd "$work"
        ulimit -s "$(ulimit -H -s)"
        export LEAN_PATH="$tree" LEAN_NUM_THREADS=1
        lean -j1 -s524288 -M6800 -DwarningAsError=true --run "$probe.lean" "$@" >"$results"
    )
    for package in $packages; do cmp "$inputs/$package.json" "$work/inputs/$package.json"; done
    if [ "$paired" = yes ]; then
        stage_pair verify
        cmp "$here/../../Makoto/Prelude.lean" "$work/Prelude.lean"
    fi
    cmp "$here/$probe.lean" "$work/$probe.lean"
    cmp "$here/$probe.expected" "$work/$probe.expected"
    cmp "$work/$probe.expected" "$work/$results"
    tail -n 1 "$work/$results"
    exit 0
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
