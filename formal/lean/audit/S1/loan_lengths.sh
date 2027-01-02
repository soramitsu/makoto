#!/usr/bin/env bash
# Share the receipt checker, source closure and serial Lean replay with
# loan_counter_rebase.sh. Only a successful offline replay exports sources.
# Shared variables and functions are initialized by loan_job and observer_init.
# shellcheck disable=SC2154,SC2034
set -euo pipefail
# shellcheck source=/dev/null
source "$(dirname "${BASH_SOURCE[0]}")/../../../native/s1_joint/proof.sh"

usage() {
    cat <<'USAGE'
Usage: bash loan_lengths.sh [--summaries | --forward] --bundle DIR --artifacts DIR
       (--report NEW | --check-report FILE) [--packet DIR] [--emit NEW]
       [--checked-dependencies DIR ...] [--export-sources NEW]
       [--compiler FILE --observer FILE --harness FILE]
       bash loan_lengths.sh --emit-projection NEW --owner DIR --artifacts DIR [--packet DIR]
USAGE
}

# Distinguish changed audit data from invalid command-line syntax.
refuse() { echo "$*" >&2; exit 1; }

# Keep the original relative paths in the driver fingerprint.
driver_hash() {
    local base=$s1/observers f
    local -a fields=()
    for f in build.sh runs.mkt s1_rows.mkt s1_vm.mkt; do fields+=(digest "$f" "$base/$f"); done
    record "${fields[@]}" >"$job/driver"
    record digest hash "$job/driver" >"$job/driver-hash"
    label "$job/driver-hash" /hash
}

# Only the verified digest of each historical producer belongs in the
# projection. Stream the exact bytes so no archived source is staged.
historical() {
    local rel=$1 size=$2 key=$3 revision expected
    revision=$(label "$config" /driver/revision)
    expected=$(label "$config" "/driver/$key")
    if [[ ${S1_HISTORICAL_SOURCE:-} ]]; then
        [[ -f $S1_HISTORICAL_SOURCE/$rel && ! -L $S1_HISTORICAL_SOURCE/$rel ]] || refuse "Missing archived $rel"
        joint guard-stdin "$size" "$expected" <"$S1_HISTORICAL_SOURCE/$rel"
    else
        GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL= git -C "$s1" --no-replace-objects cat-file blob "$revision:$rel" |
            joint guard-stdin "$size" "$expected"
    fi
}

# The observer of this tree reproduces the archived trace, so a change of it
# needs another comparison with the pinned runs.
archived_driver() {
    local actual
    actual=$(driver_hash)
    [[ $actual == "$(label "$config" /driver/observer)" ]] || refuse 'Forwarding observer changed'
    historical formal/lean/audit/NativeProof/interpreter_driver.py 1035 archived
}

# The native release host checks the frozen compiler and observer. Each
# call gets a separate temporary source tree and a fresh trace directory.
capture_sample() {
    local name=$1 dest=$2 total=$3 src=$models/$1.mkt scratch=$job/capture-$1
    mkdir "$scratch"
    if [[ $name == Forward ]]; then src=$s1/LoanForward.mkt; fi
    case $name in
        Single|Forward) loan length-edits "$src" "$name" >"$scratch/edits" ;;
        *) : >"$scratch/edits" ;;
    esac
    bash "$s1/open_cases/host.sh" variant "$compiler" "$observer_tool" "$src" "$dest" \
        "$scratch/edits" "$scratch/controls"
    cat "$scratch/controls" >>"$job/refused"
    (job=$scratch; capture "$dest" "$harness" 0 "$total" "$scratch/traces.gz")
    "$S1_BORROW" expand "$scratch/traces.gz" >"$scratch/traces"
}

capture_lengths() {
    local kind=$1 dir=$2 name before after
    local -a parts=()
    mkdir "$dir"
    : >"$job/refused"
    if [[ $kind == lengths ]]; then
        mkdir "$dir/samples"
        for name in Single Flat Deep Pair; do
            capture_sample "$name" "$dir/samples/$name" "$(sample_count "$name")"
            parts+=(json "$name" "$job/capture-$name/traces")
        done
        record "${parts[@]}" >"$job/traces"
    else
        before=$(driver_hash)
        capture_sample Forward "$dir/Forward" 3
        cp "$job/capture-Forward/traces" "$job/traces"
        mkdir "$job/vm"
        sh "$s1/observers/build.sh" "${MAKOTO_SEED:-$s1/../../../../target/toolchain/makoto-seed}" \
            "$job/vm/observe" runs
        "$job/vm/observe" forward "$dir/Forward/core.json" >"$job/effects"
        gzip -n -9 -c "$job/effects" >"$dir/interpreter.json.gz"
        after=$(driver_hash)
        [[ $before == "$after" ]] || refuse 'Forwarding driver changed during capture'
        driver=$after
    fi
    gzip -n -9 -c "$job/traces" >"$dir/observed.json.gz"
    joint lines "$job/refused" >"$dir/controls.json"
}

sample_count() { if [[ $1 == Single ]]; then echo 1; else echo 3; fi; }

# Regenerate the expected host calls from the released weights. Flat's
# two direct controls get full matrices, with no collapsed selector.
validate_sample() {
    local name=$1 folder=$2 dir=$3 sample=$models/$1.mkt k count calls pin
    count=$(sample_count "$name")
    [[ ! -L $folder ]] || refuse 'Expected a regular release directory'
    mkdir "$dir"
    if [[ $name == Forward ]]; then
        sample=$s1/LoanForward.mkt
        cp "$dir/../observed" "$dir/observed"
    else
        project "$dir/../observed" "/$name" >"$dir/observed"
    fi
    pin=$(label "$config" "/archives/$name")
    bash "$s1/open_cases/host.sh" identity "$folder" "$sample" "$count" "$pin" >"$dir/release"
    cp "$job/kernel" "$dir/expected-kernel"
    "$S1_BORROW" samples "$dir" "$folder" "$observer/observations.json" "$name" >"$dir/selectors"
    for ((k=0;k<count;k++)); do
        if [[ $name != Flat || $k == 0 ]]; then
            "$S1_LOAN_OBSERVER" observe row "$dir/$k.packet" "$dir/$k.receipt" >/dev/null
        fi
    done
    calls=$(<"$dir/calls")
    [[ $calls =~ ^[1-9][0-9]*$ ]] || return 1
    for ((k=0;k<calls;k++)); do
        "$KERNEL_CASES" matrix "$dir/$k.matrix" >"$dir/$k.actual"
        "$S1_DATA" observation "$dir/$k.expected" "$dir/$k.actual" >/dev/null
    done
    loan lengths "$name" "$folder" "$cases" >"$dir/module"
}

observations() {
    local kind=$1 folder=$2 dir=$3 key
    "$S1_BORROW" expand "$folder/observed.json.gz" >"$dir/observed"
    key=$(label "$config" "/observed/$kind")
    joint guard "$dir/observed" "$key" >/dev/null
    project "$config" "/controls/$kind" >"$dir/controls"
    cmp "$dir/controls" "$folder/controls.json"
    local -a fields=(digest traces "$dir/observed" json controls "$dir/controls")
    for key in compiler observer harness; do
        project "$config" "/$key" >"$dir/$key"
        fields+=(json "$key" "$dir/$key")
    done
    record "${fields[@]}" >"$dir/metadata"
}

verify_lengths_report() {
    local dir=$1 raw=$2 pin=$3
    joint guard "$raw" "$pin" >/dev/null
    joint checked "$dir/inputs" "$raw" >"$dir/reconstructed"
    pretty "$dir/reconstructed" >"$dir/expected"
    cmp "$raw" "$dir/expected"
}

lengths_parent() {
    local dir=$job/rebase
    mkdir "$dir"
    release_record "$artifacts/combined" 24 >"$dir/release"
    loan_parents "$owner" "$job/loan-map"
    rebase_extension "$artifacts/combined" "$owner" "$artifacts/rebase/observed.json.gz" "$dir"
    rebase_projection "$dir" "$job/loan-map"
    verify_lengths_report "$dir" "$artifacts/rebase/report.json" "$(label "$config" /parent)"
    project "$dir/observed" /3/kernel >"$job/kernel"
}

lengths_projection() {
    local dir=$1 folder=$2 name
    local -a sample_fields=() modules=()
    mkdir "$dir"
    observations lengths "$folder" "$dir"
    # Reject hidden extras, links and missing samples before processing.
    local -a entries
    shopt -s nullglob dotglob
    entries=("$folder/samples/"*)
    shopt -u nullglob dotglob
    [[ ${#entries[@]} == 4 ]] || refuse 'Expected exactly four length samples'
    for name in Single Flat Deep Pair; do
        validate_sample "$name" "$folder/samples/$name" "$dir/$name"
        record json selectors "$dir/$name/selectors" >"$dir/$name/extra"
        extend "$dir/$name/release" "$dir/$name/extra" >"$dir/$name/inputs"
        sample_fields+=(json "$name" "$dir/$name/inputs")
        modules+=(text "LoanLengths$name" "$dir/$name/module")
    done
    record "${sample_fields[@]}" >"$dir/samples"
    record json samples "$dir/samples" >"$dir/sample-map"
    extend "$dir/metadata" "$dir/sample-map" >"$dir/production"
    loan lengths Merged "$artifacts/combined" "$cases" >"$dir/merged"
    record "${modules[@]}" text LoanLengthsMerged "$dir/merged" >"$dir/generated"
    joint surface "$s1" "$config" "$dir/generated" >"$dir/source"
    cp "$job/rebase/all" "$dir/prior"
    extend "$dir/prior" "$dir/source" >"$dir/all"
    closure "$dir/all" LoanLengthsNegative LoanLengthsFlat LoanLengthsPair >"$dir/reachable"
    cmp "$dir/all" "$dir/reachable"
    for name in modules targets roots; do joint words "$config" "/$name" >"$dir/$name"; done
    "$S1_CALLS" theorems "$dir/roots" "$dir/modules" "$dir/targets" >"$dir/audit"
    digest_map "$dir/prior" >"$dir/parents"
    digest_map "$dir/source" >"$dir/digests"
    record string parent "$(label "$config" /parent)" json prior "$dir/parents" json extension "$dir/digests" \
        json production "$dir/production" digest audit "$dir/audit" >"$dir/inputs"
}

# Both semantic stages restrict the prior modules to actual dependencies
# and require every extension module to be reachable from the named root.
semantic_projection() {
    local kind=$1 dir=$2 previous=$3 plan=$cases/$1.json
    surface "$kind" "$dir/generated" >"$dir/source"
    extend "$previous/all" "$dir/source" >"$dir/combined"
    closure "$dir/combined" "$(label "$plan" /root)" >"$dir/all"
    joint prior "$dir/all" "$dir/source" >"$dir/prior"
    loan "$kind" "$plan" "$cases/Audit.lean.in" >"$dir/audit"
    loan walk "$plan" "$cases/Semantic.lean.in" >"$dir/sweep"
    digest_map "$dir/prior" >"$dir/parents"
    digest_map "$dir/source" >"$dir/digests"
    project "$plan" /controls >"$dir/controls.list"
    project "$plan" /exclude >"$dir/exclusions"
    record json prior "$dir/parents" json extension "$dir/digests" digest audit "$dir/audit" \
        digest sweep "$dir/sweep" json controls "$dir/controls.list" json exclusions "$dir/exclusions" >"$dir/common"
    extend "$dir/common" "$dir/specific" >"$dir/inputs"
}

summaries_projection() {
    local dir=$1 k prefix raw path file
    local -a generated=()
    mkdir "$dir"
    for k in 0 1 2 3 4 5; do
        prefix=Index$k
        path=$owner/certificate/observed/$prefix
        raw=$owner/s1/nested-indices/$prefix
        printf '%s' "$k" >"$dir/index"
        # Both JSON inputs must already use the canonical wire format.
        for file in "$raw.inventory.json" "$path/arith.ofuda"; do
            project "$file" . >"$dir/canonical"
            cmp "$file" "$dir/canonical"
        done
        loan summary "$dir/index" "$raw.core.json" "$raw.inventory.json" "$path/arith.ofuda" \
            "$path/arith.evidence" "$cases/Summary.lean.in" "$cases/Ticket.lean.in" >"$dir/$prefix"
        generated+=(text "LoanSummary$prefix" "$dir/$prefix")
    done
    record "${generated[@]}" >"$dir/generated"
    printf '[0,1,2,3,4,5]' >"$dir/archives"
    project "$cases/summaries.json" /positions >"$dir/positions"
    record string parent "$(label "$config" /report)" json archives "$dir/archives" \
        json positions "$dir/positions" >"$dir/specific"
    semantic_projection summaries "$dir" "$job/lengths"
}

forward_projection() {
    local dir=$1 folder=$2
    mkdir "$dir"
    observations forward "$folder" "$dir"
    validate_sample Forward "$folder/Forward" "$dir/Forward"
    # Preserve the exact line ending of the interpreter stream for its pin.
    gzip -cd "$folder/interpreter.json.gz" >"$dir/operations"
    joint guard "$dir/operations" "$(label "$config" /runs)" >/dev/null
    loan effects "$dir/operations" >"$dir/rows"
    local -a source=(digest source "$s1/observers/s1_vm.mkt")
    if [[ ! $driver ]]; then
        driver=$(archived_driver)
        local hash
        hash=$(historical formal/lean/audit/S1/loan_forward.rs 2850 source)
        source=(string source "$hash")
    fi
    record digest trace "$dir/operations" "${source[@]}" string driver "$driver" \
        count count "$dir/rows" digest evaluation "$models/Evaluate.lean.in" digest rows "$dir/rows" >"$dir/vm"
    record json release "$dir/Forward/release" json selectors "$dir/Forward/selectors" \
        json interpreter "$dir/vm" >"$dir/release-inputs"
    extend "$dir/metadata" "$dir/release-inputs" >"$dir/production"
    record text LoanForwardEvidence "$dir/Forward/module" >"$dir/generated"
    record string parent "$(label "$cases/summaries.json" /pin)" json production "$dir/production" >"$dir/specific"
    semantic_projection forward "$dir" "$job/summaries"
}

semantic_report() {
    local kind=$1 dir=$2 raw=$3 mode=$4 key
    loan "$mode" "$cases/$kind.json" "$dir/inputs" "$raw" >/dev/null
    for key in replay assumptions dependencies; do project "$raw" "/$key" >"$dir/from-$key"; done
    save_record json inputs "$dir/inputs" json replay "$dir/from-replay" json assumptions "$dir/from-assumptions" \
        json dependencies "$dir/from-dependencies" >"$dir/expected"
    cmp "$raw" "$dir/expected"
}

main() {
    local kind=lengths title=LoanLengths packet='' archive='' report='' emit='' export_sources=''
    local forward='' summaries='' compiler='' observer_tool='' harness='' driver='' emit_projection=''
    local bundle='' owner='' artifacts='' key dest jobs=1 sample_packet
    local -a trusted=() args=()
    # Keep the public option names while sharing the stage option reader.
    for key in "$@"; do
        case $key in
            --checked-dependencies|--checked-dependencies=*) args+=("${key/checked-dependencies/checked}") ;;
            --observer|--observer=*) args+=("${key/observer/observer-tool}") ;;
            --check-report|--check-report=*) args+=("${key/check-report/archive}") ;;
            *) args+=("$key") ;;
        esac
    done
    loan_options 'bundle owner artifacts packet checked report archive emit export-sources compiler observer-tool harness emit-projection' \
        'summaries forward' ${args[@]+"${args[@]}"}
    [[ $artifacts && ! ( $forward && $summaries ) ]] || fail 'Supply --artifacts and choose one stage'
    if [[ $emit_projection ]]; then
        [[ $owner && ! $bundle && ! $report && ! $archive && ! $forward && ! $summaries && ! $emit &&
           ! $compiler && ! $observer_tool && ! $harness && ${#trusted[@]} == 0 ]] || fail 'Expected an offline length projection'
        require_new "$emit_projection"
    else
        [[ $bundle && ! $owner ]] || fail 'Supply --bundle'
        owner=$bundle
        [[ ( $report && ! $archive ) || ( ! $report && $archive ) ]] || fail 'Choose one report mode'
    fi
    [[ ! $export_sources || ( $archive && $forward ) ]] || fail 'Export requires --forward and --check-report'
    if [[ $compiler || $observer_tool || $harness ]]; then
        [[ $compiler && $observer_tool && $harness && $report ]] || refuse 'Capture requires a report and all three tools'
    fi
    [[ ! $archive || ${#trusted[@]} == 0 ]] || refuse 'Offline comparison takes no compiled objects'
    if [[ $summaries ]]; then
        [[ ! $packet && ! $compiler ]] || fail 'Summaries use the ownership and length archives'
        kind=summaries
        title=LoanSummary
    elif [[ $forward ]]; then
        [[ ! $compiler || $packet ]] || refuse 'Supply a fresh --packet for forwarding capture'
        kind=forward
        title=LoanForward
    fi
    for dest in "$emit" "$report" "$export_sources"; do if [[ $dest ]]; then require_new "$dest"; fi; done
    if [[ -d $owner/ownership ]]; then owner=$owner/ownership; fi
    owner=$(cd "$owner" && pwd -P)
    artifacts=$(cd "$artifacts" && pwd -P)
    packet=${packet:-$artifacts/$kind}
    if [[ $compiler ]]; then require_new "$packet"; fi
    loan_job
    observer_init
    models=$cases/lengths
    config=$models/plan.json
    if [[ $compiler ]]; then
        packet=$(absolute "$packet")
        harness=$(absolute "$harness")
        compiler=$(absolute "$compiler")
        observer_tool=$(absolute "$observer_tool")
        capture_lengths "$kind" "$packet"
    fi
    lengths_parent
    sample_packet=$artifacts/lengths
    if [[ $kind == lengths ]]; then sample_packet=$packet; fi
    lengths_projection "$job/lengths" "$sample_packet"
    if [[ $emit_projection ]]; then
        mkdir "$emit_projection"
        cp "$job/lengths/"{prior,source,audit,inputs} "$emit_projection/"
        return
    fi
    if [[ $kind != lengths ]]; then
        verify_lengths_report "$job/lengths" "$artifacts/lengths/report.json" "$(label "$config" /report)"
        summaries_projection "$job/summaries"
    fi
    if [[ $kind == forward ]]; then
        semantic_report summaries "$job/summaries" "$artifacts/summaries/report.json" archive
        forward_projection "$job/forward" "$packet"
    fi
    out=$job/$kind
    echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) $kind modules."
    if [[ $emit ]]; then
        args=(text "${title}Audit" "$out/audit")
        if [[ $kind != lengths ]]; then args+=(text "${title}Dependencies" "$out/sweep"); fi
        record "${args[@]}" >"$out/extra"
        extend "$out/all" "$out/extra" >"$out/emitted"
        mkdir "$emit"
        "$S1_PACKAGE" incremental "$out/emitted" "$emit" >/dev/null
    fi
    if [[ $archive ]]; then
        if [[ $kind == lengths ]]; then
            verify_lengths_report "$out" "$archive" "$(label "$config" /report)"
        else
            semantic_report "$kind" "$out" "$archive" archive
        fi
        if [[ $export_sources ]]; then publish "$out/all" "$export_sources"; fi
        echo "Reconstructed the sealed $kind report without Lean execution."
        return
    fi
    [[ $(lean --version) == 'Lean (version 4.30.0,'* ]] || refuse 'Requires Lean 4.30.0'
    begin_proof "$out"
    args=(json inputs "$out/inputs" json replay "$out/logs" lines assumptions "$out/assumptions")
    if [[ $kind != lengths ]]; then
        joint_lean "$tree" --stdin <"$out/sweep" | tee "$out/dependencies"
        args+=(lines dependencies "$out/dependencies")
    fi
    if [[ $kind == forward ]]; then
        joint_lean "$tree" --stdin <"$models/Evaluate.lean.in" >"$out/vm-output"
        joint lines "$out/vm-output" >"$out/values"
        [[ $(joint size "$out/values" .) == 1 ]] || refuse 'Expected a single Lean result'
        project "$out/values" /0 >"$out/actual"
        cmp "$out/actual" "$out/rows"
        echo 'All 1280 interpreter results agree with the Lean effect evaluator.'
    fi
    save_record "${args[@]}" >"$out/report"
    if [[ $kind == lengths ]]; then
        joint checked "$out/inputs" "$out/report" >/dev/null
    else
        semantic_report "$kind" "$out" "$out/report" record
    fi
    publish "$out/report" "$report"
    echo "Wrote $report"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then main "$@"; fi
