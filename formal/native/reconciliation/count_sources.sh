#!/usr/bin/env bash
# Shared native observers for the retained and freshly compiled proof.
# The caller supplies a private workspace, plus a source and input root.
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"

count_init() {
    reservation_init
    : "${archive:=}" "${mutations:=}"
    python=${PYTHON:-python3.12}
    checks=${CLOSURE_CHECKS:-$(build_reader closure_checks)}
    bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
    catalog=$here/goal_transitions/releases.json
}

benchmark() {
    local file=$1
    shift
    "$python" -OB "$bench/$file.py" "$@"
}

# Copy the two commands into a new directory. The Makoto programs start
# their helpers from ../libexec/makoto, and a recorded older pair has none.
# The digests of the two commands bind the helpers too: kamotsu holds the
# SHA-256 digest of each one and refuses any other, and makotoc starts only
# the kamotsu beside it.
copy_tools() {
    mkdir "$2"
    cp "$1/kamotsu" "$1/makotoc" "$2/"
    if [[ -d $1/../libexec/makoto ]]; then
        mkdir "$2/../libexec"
        cp -R "$1/../libexec/makoto" "$2/../libexec/"
    fi
}

study() { "$checks" "count-$1" "$here" "$archive" "$work"; }

# Reject a symlink or special file before editing any private copy.
private_copy() {
    "$checks" count-copy "$here" "$1" "$2"
}

count_inputs() {
    CLOSURE_CHECKS=$checks bash "$here/carry_run.sh" --count-source --archive "$archive" --observe "$work" "$@" >"$work/observed"
    image=${MACHO_IMAGE:-$(build_reader image)}
    adapter=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
    llvm=${MAKOTO_LLVM_BATCH:-${LLVM_BATCH:-$(build_reader llvm_batch)}}
    transitions=${GOAL_TRANSITIONS:-$(build_reader goal_transitions)}
    cp "$archive/count-run/measure" "$work/measure"
    "$image" index "$work/measure" >"$work/index"
    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
    "$image" code "$work/measure" "$work/selectors" >"$work/code"
    study parts >"$work/addresses"
    read -r start target <"$work/addresses"
    cmp "$work/body" "$work/linked"
}

project() {
    "$transitions" project count "$catalog" "$package" "$work/expected" "$archive/grouped-run/package"
}

decode() { "$llvm" listing 3 "$target" 299 "$1" "$2"; }

count_generate() {
    local parent=$1 prior=$1/grouped-proof caller=$work/caller
    local rows schedule walk timed base wrapper panic depth
    rows=${MAKOTO_DELTA_ROWS:-$(build_reader delta_rows)}
    schedule=${LEAN_SCHEDULE:-$(build_reader lean_schedule)}
    walk=${BATCH_WALK:-$(build_reader batch_walk)}
    timed=${TIMED_CLOSURE:-$(build_reader timed_closure)}
    "$image" code "$archive/grouped-run/measure" "$work/selectors" >"$work/prior-code"
    study prepare >"$work/entry"
    "$rows" typed-headroom count "$work/count-core" "$here/delta_rows/program.json" \
        "$here/delta_rows/headroom.json" "$here/delta_rows/payment.json" >"$work/sites"
    "$rows" related-controls count "$work/count-core" "$work/grouped-core" \
        "$here/CountCore.lean.in" >"$work/related"
    "$walk" emit-count "$work/body" "$here/CountMachine.lean.in" "$work/decoded" >"$work/CountMachine"
    "$adapter" call-entry "$start" "$target" "$work/bridge" "$work/measure" "$work/entry" \
        "$here/AdapterCall.lean.in" >"$work/AdapterCall"
    "$adapter" spans "$work/bridge" "$prior/AdapterGuard.lean" "$prior/DescriptorMemory.lean" \
        "$prior/AdapterExit.lean" >"$work/spans"

    mkdir "$caller"
    "$timed" caller-select "$work/measure" "$work/index" >"$caller/keys"
    "$image" code "$work/measure" "$caller/keys" >"$caller/code"
    "$checks" parts "$caller" >"$caller/addresses"
    read -r base wrapper panic <"$caller/addresses"
    depth=$("$timed" frame "$work/body")
    [[ $depth == 128 ]] || { echo "expected a frame of 128 bytes, found $depth" >&2; exit 1; }
    "$timed" lift "$caller/body" "$base" "$wrapper" "$panic" "$here/Timed.lean.in" "$depth" >"$work/driver"
    "$checks" count-generate "$here" "$parent" "$work" >"$work/generated"
    "$schedule" driver "$work/timed" "$work/start" "$here/Wrapper.lean.in" "$work/guard" \
        "$work/harness" "$prior/Wrapper.lean" "$prior/Timed.lean" >"$work/bound"
}

# A refusal counts only when the independent reader gives the expected
# diagnostic.
reject() {
    local label=$1 reason=$2
    shift 2
    if "$@" >"$work/unexpected" 2>"$work/why" || ! grep -Fq -- "$reason" "$work/why"; then
        echo "missing expected refusal for $label" >&2
        cat "$work/why" >&2
        exit 1
    fi
    printf '%s\n' "$label" >>"$work/rejected"
}

projection_controls() {
    local family=$1 staging=${2:-} key part label reason dest module core
    core=$package/target/release/niue_fee_reconciliation
    module=$package/src/reconciliation
    "$mutations" project "$family" "$module.mkt" "$module.spec.mkt" "$core" "$core.ofuda" >"$work/project-edits"
    if [[ $family == carry || $family == payment ]]; then
        "$staging" edits "$family" "$work" >"$work/receipt-plan"
    else
        "$checks" "$family-receipts" "$here" "$archive" "$work" >"$work/receipt-plan"
    fi
    while IFS=$'\t' read -r key part label reason; do
        case $part in
            module) dest=$module.mkt ;;
            spec) dest=$module.spec.mkt ;;
            core) dest=$core ;;
            ofuda) dest=$core.ofuda ;;
            *) exit 1 ;;
        esac
        mv "$dest" "$work/saved"
        mv "$work/$key" "$dest"
        reject "$label" "$reason" project
        mv "$work/saved" "$dest"
    done <"$work/receipt-plan"
}
