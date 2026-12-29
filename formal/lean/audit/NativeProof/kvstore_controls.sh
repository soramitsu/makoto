#!/usr/bin/env bash
# Exercise the linked store and library refusals, then optionally replay
# the C histories and their Lean proofs from a fresh working directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    cat <<'EOF'
usage: bash kvstore_controls.sh [--release] [--sanitize] [--lean [--export-history NEW_DIR]]

Use --release for the Rust observers and --sanitize for ASan and UBSan.
Use --lean from lake env for the table, allocator and caller proofs.
EOF
}
invalid() { usage >&2; exit 2; }
lean=0 release= sanitize=0 sanitizers= destination=
while (( $# )); do
    case $1 in
        --lean) lean=1 ;;
        --sanitize) sanitize=1 sanitizers=--sanitize ;;
        --release) release=--release ;;
        --export-history) [[ $# -ge 2 && -n $2 ]] || invalid
            destination=$2
            shift ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ ! $destination || ( $lean == 1 && ! -e $destination && ! -L $destination ) ]] || invalid

work=$(mktemp -d "${TMPDIR:-/tmp}/store-controls.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/table_inputs/replay.sh"
. "$here/direct_controls/direct.sh"

# Build each reader once. Capture executables and temporary proof files
# stay out of the exported evidence.
arena_modules() (
    local mode=$1 size=$2 dir=$work/evidence-$1 name target=$work
    mkdir "$dir"
    case $mode in
        sources) bash "$here/arena_capture.sh" --history "$work" --stage-models "$dir" ;;
        arena)
            check_direct 0
            cp "$work/heaps/arena.json" "$dir/" ;;
        plain) bash "$here/arena_capture.sh" --history "$work" $sanitizers --plain --stage-proofs "$dir" ;;
        transfer) bash "$here/arena_capture.sh" --history "$work" $sanitizers --stage-proofs "$dir" ;;
    esac
    (cd "$dir"; bash "$here/capture_proofs.sh" "--$mode" > modules)
    if [[ $(wc -l < "$dir/modules") -ne $size || $(LC_ALL=C sort -u "$dir/modules" | wc -l) -ne $size ]]; then
        echo "Incomplete observer proof list for $mode" >&2
        exit 1
    fi
    if [[ $mode != sources ]]; then
        target=$dir
        export LEAN_PATH="$dir:$LEAN_PATH"
    fi
    cd "$target"
    while IFS= read -r name; do
        stage_lean_module "$name" "$dir/$name.evidence" </dev/null
        if [[ $mode == sources ]]; then echo "$name passed Lean and leanchecker."; fi
    done < "$dir/modules"
    if [[ $mode != sources ]]; then
        sed "s/@build@/$compiler/g" "$here/capture_proofs/$mode.txt"
    fi
)

prove_arena() (
    local history=$work readback=1
    capture_tools
    branch_tools
    build_capture_tool capture_proofs CAPTURE_PROOFS
    build_capture_tool transfer_proofs TRANSFER_PROOFS
    build_capture_tool provenance_tags PROVENANCE_TAGS
    build_capture_tool assignment_cases ASSIGNMENT_CASES
    build_capture_tool descriptor_paths DESCRIPTOR_PATHS
    build_capture_tool descriptor_scopes DESCRIPTOR_SCOPES
    mkdir "$work/heaps"
    bash "$here/arena_capture.sh" --history "$history" $sanitizers --export-heaps "$work/heaps"
    arena_modules sources 399
    arena_modules arena 1
    arena_modules plain 2
    arena_modules transfer 47
)
project_table() {
    bash "$here/table_projection/check.sh" --core "$work/core.json" "$@"
}
store_observer() {
    local name=$1 mode=$2
    mkdir "$work/$name"
    sh "$here/interpreter_driver.sh" --linked "$work/artifacts" "$here/$name.rs" "$work/$name/observe"
    bash "$here/$mode.sh" --history "$work" --observer "$work/$name/observe" $sanitizers
}
table_controls() (
    local name file rejected
    cd "$work"
    mkdir -p audit/NativeProof
    cp "$here/AxiomCheck.lean" audit/NativeProof/
    lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean
    for name in ByteReserve ByteCopy WideReserve; do
        file=audit/NativeProof/$name
        cp "$here/$name.lean" "$file.lean"
        lean -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean"
        leanchecker "audit.NativeProof.$name"
    done
    echo "Checked byte extension after a successful reservation in Lean and leanchecker."
    project_table --module GetAllocation > body
    stage_lean_module GetAllocation body
    echo "Checked get, both measured copies, selected bytes and reservation traces. Rejected eight dataflow changes and distinguished two inverted guards and a false miss."
    stage_lean_module ReadReserve "$here/ReadReserve.lean.inc"
    project_table --module SearchExecution > body
    stage_lean_module SearchRead "$here/SearchRead.lean.inc"
    stage_lean_module SearchExecution body
    echo "Checked hash, equality, first-match lookup and allocation replies. Rejected four changed loops and proved their counterexamples."
    rejected=$(project_table --updates)
    [[ $rejected =~ ^[0-9]+$ ]]
    stage_lean_module TableUpdates "$here/TableUpdates.lean.inc"
    echo "Checked the table view, writes, refusals and restored reads. Rejected $rejected changes to eight table functions."
    bash "$here/demo_projection/check.sh" --history "$work" --module DemoTable > body
    stage_lean_module DemoTable body
    echo "Reproduced all 29 Core traces from the empty table, writes, saved values and growth decisions."
    store_observer retry_execution retry_execution
    store_observer table_cases table_c
    prove_arena
)
build_capture_tool linked_controls LINKED_CONTROLS
build_capture_tool collection_audit COLLECTION_AUDIT
build_capture_tool linked_text LINKED_TEXT
build_capture_tool reserve_audit RESERVE_AUDIT
bash "$here/linked_text/observe.sh" "$work" $release > "$work/definitions"
bash "$here/linked_controls/check.sh" --states "$work"
if (( sanitize )); then
    bash "$here/reserve_audit/check.sh" wide_reserve --c "$work/process.c" --sanitize
fi
bash "$here/reserve_audit/check.sh" byte_copy --c "$work/process.c"
if (( lean )); then
    export LEAN_PATH="$work:${LEAN_PATH:?run from lake env}"
    direct_tools
    build_capture_tool table_projection TABLE_PROJECTION
    build_capture_tool demo_projection DEMO_PROJECTION
    build_capture_tool table_reader TABLE_READER
    build_capture_tool table_replay TABLE_REPLAY
    build_capture_tool payload_trace PAYLOAD_TRACE
    build_capture_tool retry_ledger RETRY_LEDGER
    table_controls
fi
bash "$here/linked_controls/check.sh" --inputs "$work" $release > "$work/summary"
if (( lean )); then
    (
        cd "$work"
        stage_lean_module Counterexamples "$here/CollectionCounterexamples.lean.inc" libraries/collections/Defs.lean
        stage_lean_module StoreCounterexamples "$here/CollectionCounterexamples.lean.inc" definitions
    )
    echo "Checked misplaced keys, shadowed entries and deletion with duplicate keys in both packages."
fi
if [[ $destination ]]; then
    mkdir "$destination"
    cp "$work"/{core.json,process.c,retries.json,allocations.json,clean.json,clean_allocations.json} \
       "$work"/{table_cases.json,table_requests.json,table_omissions.json,payload_owners.json,arena.json} \
       "$work"/*.lean "$destination/"
fi
cat "$work/summary"
