#!/usr/bin/env bash
# Shared process host for the independent loan release and replay stages.
set -euo pipefail
# shellcheck source=stages.sh
source "$(dirname "${BASH_SOURCE[0]}")/stages.sh"
counter_pin=39e11af694814b764780b3429f6b9049f34bc38ec16499bc5add266999910e02
counter_trace=8b82b502f95033a78e5e2fdcb28d56e4848f3b4a107ea31075fe6117e749013d

fail() { echo "$*" >&2; exit 2; }
reject_input() { echo "$*" >&2; exit 1; }
require_new() { [[ $1 && ! -e $1 && ! -L $1 ]] || reject_input "Expected fresh output: $1"; }
publish() { (set -C; cat "$1" >"$2"); }
absolute() { (cd "$(dirname "$1")" && printf '%s/%s\n' "$(pwd -P)" "$(basename "$1")"); }
pretty() { "$S1_PACKAGE" encode "$1"; }
save_record() {
    record "$@" >"$job/document"
    pretty "$job/document"
}

loan_job() {
    job=$(mktemp -d "${TMPDIR:-/tmp}/loan-proof.XXXXXXXX")
    job=$(cd "$job" && pwd -P)
    trap 'rm -rf "$job"' EXIT
    trap 'exit 1' INT TERM HUP
    loan_init
    tree=$job/lean
    out=$job/result
    mkdir "$out"
}

# Replay only the parent set identified by the regenerated import
# closure. Reuse turns on an explicit local trust assumption.
begin_proof() {
    local inputs=$1
    mkdir "$tree"
    trusted_count=0
    if (( ${#trusted[@]} )); then
        reuse_group "$inputs/prior" "$tree" "${trusted[@]}"
        trusted_count=$(joint size "$inputs/prior" .)
        echo "Using $trusted_count previously checked parent objects."
    else
        joint_replay "$inputs/prior" "$tree" "$job/first" "$jobs" "$job/parent-results"
    fi
    joint_replay "$inputs/source" "$tree" "$job/proof" "${2:-$jobs}" "$inputs/logs"
    if [[ -f $inputs/audit ]]; then
        joint_lean "$tree" --stdin <"$inputs/audit" | tee "$inputs/assumptions"
    fi
}

prepare_counter() {
    local root=$1
    release_record "$root" 24 >"$job/counter-release"
    machine_parents "$bundle"
    machine_extension "$root"
}

prepare_suffix() {
    local folder=$1 prefix=$2 suffix=$3
    observer_init
    mkdir "$job/claims" "$job/rebase" "$job/weights"
    cp "$job/counter-release" "$job/rebase/release"
    cp "$job/counter-release" "$job/weights/release"
    claims_source "$folder" "$bundle" "$job/claims"
    rebase_extension "$folder" "$bundle/ownership" "$prefix" "$job/rebase"
    weight_extension "$folder" "$bundle" "$suffix" "$job/weights"
}

# Capture under a private copy of the source with the harness identity
# checked before and after. The executable never sees the user's package.
capture() {
    local folder=$1 harness=$2 first=$3 stop=$4 dest=$5 path id i=0 hash
    local root=$job/capture
    require_new "$dest"
    mkdir -p "$root"/{src,empty,traces}
    cp "$folder/"{main.mkt,main.spec.mkt} "$root/src/"
    cp "$folder/"{Kamotsu.toml,Kamotsu.lock} "$root/"
    cp "$harness" "$root/harness"
    chmod 500 "$root/harness"
    hash=$(label "$observer/observations.json" /harness)
    joint guard "$root/harness" "$hash" >/dev/null
    joint issuance "$folder/arith.ofuda" "$first" "$stop" >"$root/receipts"
    while read -r path id; do
        (
            cd "$root"
            export PATH="$root/empty" ELAN_HOME="$root/absent" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1
            export MAKOTO_AUDIT_PACKAGE=$root MAKOTO_AUDIT_GOAL=$id
            export MAKOTO_AUDIT_EVIDENCE=$folder/arith.evidence/$path MAKOTO_AUDIT_TRACE=$root/traces/$i.json
            "$root/harness" --ignored --exact native_proof::audit::export </dev/null >/dev/null
        )
        i=$((i+1))
    done <"$root/receipts"
    joint guard "$root/harness" "$hash" >/dev/null
    [[ $i == "$((stop-first))" ]] || fail "expected $((stop-first)) receipts, found $i"
    "$S1_BORROW" array "$root/traces" "$i" >"$root/stream"
    gzip -n -9 -c "$root/stream" >"$root/compressed"
    "$S1_BORROW" gzip "$root/compressed" "$root/stream" "$(uname -s)" >"$root/checked"
    publish "$root/checked" "$dest"
}

check_compare() {
    local rust=$1 lean=$2 pin=$3 target=$4
    joint guard "$rust" "$pin" >/dev/null
    loan trace "$rust" >"$target.profile"
    loan compare "$rust" "$lean" >"$target.observed"
    joint comparison "$target.profile" "$target.observed" >"$target.comparison"
    loan controls "$rust" "$lean" >"$target.mutations"
}

# Feed every actual changed source to Lean. A missing module or an
# unrelated failure is never counted as a successful mutation test.
negative_claims() {
    local edits=$1 token=$2 i rc n
    n=$(joint size "$edits" .)
    : >"$job/rejections"
    for ((i=0;i<n;i++)); do
        label "$edits" "/$i/1" >"$job/mutant"
        rc=0
        joint_lean "$tree" --stdin <"$job/mutant" >"$job/mutation" || rc=$?
        [[ $rc -eq 1 && $(grep -o error "$job/mutation" | wc -l | tr -d ' ') == 1 ]] || fail 'the changed module does not fail with one error'
        grep -Fq 'Type mismatch' "$job/mutation"
        grep -Fq "$token" "$job/mutation"
        project "$edits" "/$i/0" >>"$job/rejections"
        printf '\n' >>"$job/rejections"
    done
    echo "Rejected $n changed claims."
}

release_variant() {
    local kind=$1 folder=$2 compiler=$3 observer_tool=$4 trace_dest=$5 fixture
    fixture=$(label "$cases/$kind.json" /fixture)
    joint release-edits "$s1/$fixture" >"$job/edits"
    bash "$s1/open_cases/host.sh" variant "$compiler" "$observer_tool" "$s1/$fixture" "$folder" \
        "$job/edits" "$job/refused"
    if [[ ! -x $job/counter ]]; then
        sh "$s1/observers/build.sh" "${MAKOTO_SEED:-$s1/../../../../target/toolchain/makoto-seed}" \
            "$job/counter" runs >&2
    fi
    "$job/counter" counter "$folder/core.json" >"$job/interpreter"
    joint guard "$job/interpreter" "$(label "$cases/$kind.json" /trace)" >/dev/null
    loan trace "$job/interpreter" >"$job/executed"
    if [[ $trace_dest ]]; then publish "$job/interpreter" "$trace_dest"; fi
}

# Every caller supplies its own allow-list. Option names become
# variables only after a literal match against that list.
loan_options() {
    local values=" $1 " switches=" $2 " key
    shift 2
    trusted=()
    while (( $# )); do
        case $1 in
            -h|--help) usage; exit 0 ;;
            --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
            --*) ;;
            *) fail "Unexpected argument $1" ;;
        esac
        key=${1#--}
        [[ $key =~ ^[a-z]+(-[a-z]+)*$ ]] || fail "Invalid option $1"
        if [[ $switches == *" $key "* ]]; then
            printf -v "${key//-/_}" '%s' 1
            shift
            continue
        fi
        [[ $values == *" $key "* ]] || fail "Unknown option $1"
        [[ $# -ge 2 && $2 && $2 != --* ]] || fail "Missing value after $1"
        case $key in
            trusted|checked) trusted+=("$(cd "$2" && pwd -P)") ;;
            work) destination=$2; work_option=$2 ;;
            out) destination=$2; out_option=$2 ;;
            *) printf -v "${key//-/_}" '%s' "$2" ;;
        esac
        shift 2
    done
    if [[ ! $jobs ]]; then
        if [[ ${stage:-} == goals ]]; then jobs=2; else jobs=1; fi
    fi
    [[ $jobs == 1 || $jobs == 2 ]] || fail 'Expected --jobs 1 or 2'
}

proof_output() {
    [[ ( $destination && ! $archive ) || ( $archive && ! $destination ) ]] || fail 'Choose fresh output or an archive'
    if [[ $archive ]]; then
        (( ! ${#trusted[@]} )) || reject_input 'Offline comparison takes no compiled objects'
    else
        require_new "$destination"
    fi
}

trace_projection() {
    local base=$1 out=$2
    surface vacancy >"$out/vacancy"
    surface inner >"$out/inner"
    surface trace >"$out/source"
    cp "$s1/LoanTraceExercise.lean" "$out/vm"
    record text LoanTraceExercise "$out/vm" >"$out/extra"
    extend "$base/final/prior" "$base/final/source" >"$out/first"
    extend "$base/nested/prior" "$base/nested/source" >"$out/second"
    joint merge "$out/first" "$out/second" >"$out/both"
    joint merge "$out/both" "$out/vacancy" >"$out/outside"
    joint merge "$out/outside" "$out/inner" >"$out/common"
    extend "$out/common" "$out/source" "$out/extra" >"$out/all"
    closure "$out/all" LoanTraceExercise >"$out/reachable"
    joint prior "$out/reachable" "$out/extra" >"$out/used"
    joint prior "$out/used" "$out/source" >"$out/prior"
    loan traced "$cases/trace.json" "$cases/Audit.lean.in" >"$out/audit"
    loan walk "$cases/trace.json" "$cases/Trace.lean.in" >>"$out/audit"
}

preservation() {
    local key=$1 prior=$2 out=$3 top
    case $key in
        order) top=LoanOrderReleased ;;
        frame) top=LoanFrameControls ;;
        *) return 2 ;;
    esac
    surface "$key" >"$out/source"
    cp "$prior" "$out/prior"
    extend "$out/prior" "$out/source" >"$out/used"
    closure "$out/used" "$top" >"$out/reachable"
    cmp "$out/reachable" "$out/used"
    loan "$key" "$cases/$key.json" "$cases/Audit.lean.in" "$cases/Order.lean.in" >"$out/audit"
}

trace_inputs() {
    local key=$1 out=$2
    digest_map "$out/prior" >"$out/before"
    digest_map "$out/source" >"$out/modules"
    record string count "$counter_pin" string nested "$(label "$cases/nested.json" /archive)" >"$out/releases"
    if [[ $key == trace ]]; then
        record digest audit "$out/audit" digest vm "$out/vm" >"$out/scripts"
        record json prior "$out/before" json modules "$out/modules" json auxiliary "$out/scripts" \
            json releases "$out/releases" >"$out/inputs"
    else
        record json prior "$out/before" json modules "$out/modules" digest audit "$out/audit" \
            json releases "$out/releases" >"$out/inputs"
    fi
}

prepare_trace() {
    local combined=$1 nested=$2 prefix=$3 suffix=$4 key=$5
    prepare_counter "$combined"
    prepare_suffix "$combined" "$prefix" "$suffix"
    mkdir "$job"/{nested,final,trace,order,frame}
    release_record "$nested" 27 >"$job/nested/release"
    execution_projection nested "$job" "$nested" "$job/nested"
    final_projection "$job" "$combined" "$job/final"
    trace_projection "$job" "$job/trace"
    if [[ $key != trace ]]; then preservation order "$job/trace/used" "$job/order"; fi
    if [[ $key == frame ]]; then preservation frame "$job/order/used" "$job/frame"; fi
    trace_inputs "$key" "$job/$key"
}

cold_sources() {
    local base=$1 out=$2
    [[ $(joint size "$base/prior" .) == 401 && $(joint size "$base/frame/used" .) == 511 ]] || fail 'other sizes of the prior sources'
    label "$base/prior" /AxiomCheck >"$out/axiom"
    record text AxiomCheck "$out/axiom" >"$out/single"
    extend "$base/frame/used" "$out/single" >"$out/shared"
    # All 400 other prerequisites must still be present and identical.
    joint select "$out/shared" "$base/prior" >"$out/overlap"
    cmp "$base/prior" "$out/overlap"
    project "$cases/cold.json" /extra >"$out/extra"
    joint selected "$s1" "$out/extra" >"$out/new"
    extend "$out/shared" "$out/new" >"$out/source"
    closure "$out/source" LoanFrameControls AxiomCheck LoanWeightsControls LoanVacancyControls \
        LoanInnerChecked LoanInnerControls >"$out/reachable"
    cmp "$out/source" "$out/reachable"
    [[ $(joint size "$out/source" .) == 516 ]] || fail 'expected 516 sources'
    digest_map "$out/source" >"$out/digests"
}

cold_projection() {
    local root=$1 out=$2
    prepare_trace "$root/combined" "$root/nested" "$root/rebase/observed.json.gz" "$root/weights/observed.json.gz" frame
    cold_sources "$job" "$out"
    save_record json machine "$job/inputs" json frame "$job/frame/inputs" json sources "$out/digests" >"$out/generated"
    # The native reader consumes the ledgers in the order of the sorted plan.
    pretty "$cases/cold.json" >"$out/plan"
    loan cold "$out/plan" "$out/generated" "$root/frame/report.json" "$root/inner/report.json" \
        "$root/machine/loan-machine.json" "$root/ordered/report.json" "$root/traced/report.json" \
        "$root/vacancy/report.json" "$root/weights/report.json" >"$out/expected"
    save_record json inputs "$out/digests" json reports "$out/expected" >"$out/reference"
}

cold_result() {
    local out=$1 data=$2
    project "$data" /reports >"$out/logs"
    joint select "$out/logs" "$job/prior-digests" >"$out/parents"
    save_record json inputs "$job/prior-digests" json reports "$out/parents" >"$out/parent"
    pretty "$data" >"$out/input"
    loan cold_record "$out/plan" "$out/reference" "$out/input" "$out/parent"
}

cold_archive() {
    local archive=$1 out=$2
    joint guard "$archive" "$(label "$cases/cold.json" /pin)" >/dev/null
    project "$archive" /inputs >"$out/saved-inputs"
    project "$archive" /reports >"$out/saved-reports"
    record json inputs "$out/saved-inputs" json reports "$out/saved-reports" >"$out/actual"
    cold_result "$out" "$out/actual" >"$out/measured"
    pretty "$out/measured" >"$out/report"
    cmp "$out/report" "$archive"
}

flow_projection() {
    local cold=$1 lengths=$2 binding=$3 out=$4
    record text LoanControlReject "$s1/LoanControlReject.lean" >"$out/extra"
    joint merge "$cold/source" "$lengths/prior" >"$out/previous"
    joint merge "$out/previous" "$lengths/source" >"$out/lengths"
    joint merge "$out/lengths" "$out/extra" >"$out/controls"
    joint merge "$out/controls" "$binding/prior" >"$out/parents"
    joint merge "$out/parents" "$binding/source" >"$out/binding"
    surface flow >"$out/flow"
    extend "$out/binding" "$out/flow" >"$out/all"
    closure "$out/all" LoanNestedUsed >"$out/reachable"
    joint select "$out/reachable" "$out/flow" >"$out/covered"
    cmp "$out/covered" "$out/flow"
    # The cold proof shares only part of this closure. Keep exactly
    # the reachable cold sources in the parent set.
    joint merge "$cold/source" "$out/reachable" >"$out/together"
    joint prior "$out/together" "$cold/source" >"$out/source"
    joint prior "$out/reachable" "$out/source" >"$out/prior"
    theorems flow >"$out/audit"
}

sparse_projection() {
    local flow=$1 traces=$2 out=$3
    extend "$flow/prior" "$flow/source" >"$out/prior"
    active 27 "$traces" >"$out/active"
    [[ $(joint size "$out/active" .) == 11 ]] || fail 'expected 11 active modules'
    joint suffix LoanActive "$out/active" >"$out/generated"
    surface sparse "$out/generated" >"$out/source"
    extend "$out/prior" "$out/source" >"$out/all"
    closure "$out/all" LoanNestedPackage >"$out/reachable"
    cmp "$out/all" "$out/reachable"
    theorems sparse >"$out/audit"
    loan walk "$cases/sparse.json" "$cases/SparseWalk.lean.in" >"$out/scans"
}

proof_digests() {
    digest_map "$1/prior" >"$1/before"
    digest_map "$1/source" >"$1/modules"
}

sparse_inputs() {
    local key=$1 out=$2 release
    release=$(label "$cases/nested.json" /archive)
    proof_digests "$out"
    case $key in
        binding)
            record json deps "$out/before" json new "$out/modules" digest audit "$out/audit" \
                string release "$release" >"$out/inputs" ;;
        flow)
            project "$cases/binding.json" /altered >"$out/refusals"
            record json prior "$out/before" json extra "$out/modules" digest audit "$out/audit" \
                string binding "$(label "$cases/binding.json" /pin)" json negative "$out/refusals" \
                string release "$release" >"$out/inputs" ;;
        sparse)
            joint hashes "$out/scans" >"$out/sweep"
            record json prior "$out/before" json extension "$out/modules" digest audit "$out/audit" \
                json sweep "$out/sweep" string release "$release" >"$out/inputs" ;;
        *) return 2 ;;
    esac
}

prepare_flow() {
    local root=$1 key=$2
    mkdir "$job"/{cold,receipts,binding,flow,sparse}
    cold_projection "$root" "$job/cold"
    bash "$s1/loan_lengths.sh" --emit-projection "$job/lengths" --owner "$bundle/ownership" \
        --artifacts "$root" --packet "$root/lengths"
    cp "$job/nested/release" "$job/receipts/release"
    receipt_projection "$root/nested" "$bundle/ownership" "$root/nested-observed.json.gz" \
        "$job/parents" "$job/receipts"
    binding_projection "$root/nested" "$job/parents" "$job/nested" "$job/receipts" "$job/binding"
    flow_projection "$job/cold" "$job/lengths" "$job/binding" "$job/flow"
    if [[ $key == sparse ]]; then sparse_projection "$job/flow" "$job/receipts/observed" "$job/sparse"; fi
}
