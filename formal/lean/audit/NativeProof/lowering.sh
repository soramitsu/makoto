#!/usr/bin/env bash
# Stage one immutable source selection and the numbered Lean lifts. Successful
# extraction alone is insufficient: each changed lift must break its consumer.
set -euo pipefail
usage() {
    echo "usage: $0 CHECK [--mutations] [--write] [--source-controls | --declaration]"
    exit "$1"
}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
proofs=$root/toolchain/nativeproof
obligations=$root/toolchain/obligations
second=/dev/null
key=${1-}
case "$key" in
    countdown_projection|countdown_emitted|countdown_guard_keys|countdown_occurrences|source_assumptions|carrier_defaults|assumption_ledger|loop_cut)
        exec bash "$here/runner/listing.sh" "$@" ;;
    recursive_descent) unit=DescentSource proof=- first=$root/toolchain/obligations/ob_schemas.mkt second=$root/toolchain/obligations/ob_term.mkt ;;
    statement_frame) unit=StatementFrameSource proof=StatementFrame first=$root/toolchain/obligations/ob_term.mkt ;;
    statement_carriers) unit=StatementCarrierSource proof=StatementCarriers first=$root/toolchain/obligations/ob_term.mkt ;;
    scheduler|worklist_table) exec bash "$here/runner/worklist.sh" "$@" ;;
    range_rules) unit=IntervalSource proof=- first=$proofs/np_ranges.mkt second=$proofs/np_num.mkt ;;
    radix_rules) unit=RadixMatchSource proof=RadixMatch first=$proofs/np_radix.mkt second=("$proofs/np_instances.mkt" "$obligations/ob_term.mkt") ;;
    radix_codec_rules) unit=RadixCodecSource proof=- first=$obligations/ob_footprint.mkt second=("$obligations/ob_ground.mkt" "$proofs/np_term.mkt") ;;
    goal_connectives) unit=GoalConnectiveSource proof=GoalConnectives first=$root/toolchain/obligations/ob_term.mkt ;;
    well_formed_types) unit=WellFormedSource proof=WellFormedDomain first=$root/toolchain/obligations/ob_render.mkt ;;
    scoped_render|field_slice|vector_slice|intern_cases) exec bash "$here/runner/sources.sh" "$@" ;;
    binder_scope) unit=BinderSource proof=BinderScope first=$root/toolchain/obligations/ob_term.mkt ;;
    context_rules) unit=ContextSource proof=ContextSubstitution first=$proofs/np_context.mkt second=$proofs/np_term.mkt ;;
    runtime_measure) unit=RuntimeMeasureSource proof=RuntimeMeasure first=$root/toolchain/interp/int_exec.mkt second=$root/toolchain/interp/int_heap.mkt ;;
    list_bounds) unit=IntervalReadSource proof=IntervalRead first=$proofs/np_ranges.mkt second=$proofs/np_num.mkt ;;
    descent_goal) unit=MeasureSource proof=Measure first=$root/toolchain/obligations/ob_state.mkt ;;
    radix_binders) unit=RadixBinderSource proof=RadixBinding first=$obligations/ob_defs.mkt second=$proofs/np_radix.mkt ;;
    context_implications) unit=ContextImplicationSource proof=ContextImplication first=$proofs/np_context.mkt second=$proofs/np_term.mkt ;;
    guarded_sum) unit=GuardedSumSource proof=GuardedSum first=$obligations/ob_schemas.mkt second=$proofs/np_sums.mkt ;;
    branch_goals) unit=BranchGoalSource proof=BranchGoal first=$root/toolchain/obligations/ob_exec.mkt ;;
    loop_goals) unit=LoopGoalSource proof=LoopGoal first=$root/toolchain/obligations/ob_exec.mkt second=$root/toolchain/obligations/ob_init.mkt ;;
    structural_intern) unit=StructuralInternSource proof=StructuralControls first=$proofs/np_lower.mkt second=("$proofs/np_expand.mkt" "$proofs/np_map.mkt") ;;
    goal_inventory) unit=GoalInventorySource proof=GoalInventory first=$root/toolchain/obligations/ob_items.mkt ;;
    initial_case) unit=InitialCaseSource proof=InitialCase first=$proofs/np_expand.mkt ;;
    storage_columns) unit=StorageColumnsSource proof=StorageColumns first=$proofs/np_lower.mkt second=("$proofs/np_rows.mkt" "$proofs/np_expand.mkt") ;;
    translate_roots) unit=TranslateRootsSource proof=TranslateRoots first=$proofs/np_lower.mkt second=$proofs/np_rows.mkt ;;
    direct_sequence) unit=DirectSequenceSource proof=DirectSequence first=$proofs/np_lower.mkt second=("$proofs/np_term.mkt" "$proofs/np_num.mkt") ;;
    record_calls) unit=RecordCallSource proof=RecordCall first=$proofs/np_records.mkt ;;
    direct_equality) unit=DirectEqualitySource proof=DirectEquality first=$proofs/np_lower.mkt second=$proofs/np_num.mkt ;;
    mixed_compare) unit=MixedCompareSource proof=MixedCompare first=$proofs/np_lower.mkt ;;
    binder_read) unit=BinderReadSource proof=BinderRead first=$proofs/np_lower.mkt second=$proofs/np_rows.mkt ;;
    pointwise_store) unit=PointwiseStoreSource proof=PointwiseStore first=$proofs/np_pointwise.mkt ;;
    pointwise_ids) unit=PointwiseIdSource proof=PointwiseIds first=$proofs/np_pointwise.mkt second=("$proofs/np_map.mkt" "$obligations/ob_term.mkt") ;;
    pointwise_copy) unit=PointwiseCopySource proof=PointwiseCopy first=$obligations/ob_copy.mkt second=("$proofs/np_term.mkt" "$obligations/ob_bodies.mkt") ;;
    statement_terms) unit=StatementTermSource proof=- first=$obligations/ob_term.mkt ;;
    statement_term_syntax) unit=StatementTermSyntax proof=- first=$proofs/observe/po_json.mkt second=("$proofs/observe/main.mkt" "$obligations/ob_goals.mkt" "$obligations/ob_term.mkt") ;;
    selector_dispatch) unit=SelectorDispatchSource proof=SelectorDispatch first=$proofs/np_translate.mkt second=("$proofs/np_parts.mkt" "$proofs/np_goal.mkt" "$proofs/np_rows.mkt" "$proofs/np_cert.mkt") ;;
    countdown_measure) unit=CountdownMeasureSource proof=CountdownMeasure first=$root/toolchain/obligations/ob_schemas.mkt ;;
    --help|-h) usage 0 ;;
    *) usage 2 >&2 ;;
esac
shift
write=false
mutations=false
controls=false
declaration=false
for arg in "$@"; do
    case "$arg" in
        --write) write=true ;;
        --mutations) mutations=true ;;
        --source-controls) [[ $key == direct_sequence ]] || usage 2 >&2; controls=true ;;
        --declaration) [[ $key == guarded_sum ]] || usage 2 >&2; declaration=true ;;
        *) usage 2 >&2 ;;
    esac
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lowering-audit.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${LOWERING_AUDIT:-} ]]; then
    cp -R "$here/lowering/Kamotsu.toml" "$here/lowering/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    LOWERING_AUDIT=$tmp/target/debug/lowering_audit
fi
cp "$here/lowering/$key.json" "$tmp/rules"
if [[ -f "$here/lowering/$key.lean.in" ]]; then
    cp "$here/lowering/$key.lean.in" "$tmp/template"
fi
cp "$first" "$tmp/first"
case "$key" in
    goal_connectives) { printf '\n'; cat "$root/toolchain/obligations/ob_render.mkt"; } >> "$tmp/first" ;;
    branch_goals) { printf '\n'; cat "$root/toolchain/obligations/ob_state.mkt"; } >> "$tmp/first" ;;
    well_formed_types)
        {
            for part in obligations/ob_world obligations/ob_term image/core_types image/core_ids; do
                printf '\n'
                cat "$root/toolchain/$part.mkt"
            done
        } >> "$tmp/first"
        ;;
    goal_inventory)
        for part in ob_contract ob_goals main; do
            printf '\n'
            cat "$root/toolchain/obligations/$part.mkt"
        done >> "$tmp/first"
        ;;
    descent_goal) { printf '\n'; cat "$root/toolchain/obligations/ob_term.mkt"; } >> "$tmp/first" ;;
    radix_binders)
        for part in ob_unfold ob_bodies ob_copy; do
            printf '\n'
            cat "$root/toolchain/obligations/$part.mkt"
        done >> "$tmp/first"
        ;;
esac
cat "${second[@]}" > "$tmp/second"
extract() { "$LOWERING_AUDIT" "$tmp/rules" "$tmp/first" "$tmp/second" "$1" "$tmp/template"; }
extract 0 > "$tmp/0.lean"
if ! "$write"; then
    diff -u "$here/$unit.lean" "$tmp/0.lean"
fi
if [[ $key == context_implications ]]; then
    # The cases need the production pass of this checkout, not its text alone.
    work=$tmp
    . "$here/production/tools.sh"
    production_observer implications IMPLICATIONS
    "$IMPLICATIONS"
fi
if "$declaration"; then
    {
        echo 'import audit.NativeProof.GuardedSum'
        cat "$obligations/golden/ledger_sum/Defs.lean" "$here/lowering/LedgerSum.lean.in"
    } > "$tmp/LedgerSum.lean"
    (
        cd "$here/../.."
        if [[ -z ${LEAN_PATH:-} ]]; then
            LEAN_PATH=$(lake env printenv LEAN_PATH)
            export LEAN_PATH
        fi
        lean -DwarningAsError=true -Dlinter.unusedVariables=false --root "$tmp" \
            -o "$tmp/LedgerSum.olean" "$tmp/LedgerSum.lean"
        LEAN_PATH="$tmp:${LEAN_PATH:-$PWD/.lake/build/lib/lean}" leanchecker LedgerSum
    )
fi
if "$mutations" || "$controls"; then
    count=$(extract --count)
    for ((i=1; i<=count; i++)); do
        extract "$i" > "$tmp/$i.lean"
    done
    if "$controls"; then
        for ((i=1; i<=count; i++)); do
            if cmp -s "$tmp/0.lean" "$tmp/$i.lean"; then
                echo "Undetected sequence change $i" >&2
                exit 1
            fi
        done
        extract --refusals
    fi
fi
if "$mutations"; then
    case "$key" in
        loop_goals|goal_inventory|well_formed_types|selector_dispatch|statement_terms|statement_term_syntax) extract --refusals ;;
    esac
    modules=("$unit")
    case "$key" in
        range_rules)
            modules+=(IntervalArithmetic IntervalExpression IntervalFacts IntervalVerdict)
            for ((i=1; i<=count; i++)); do
                case "$i" in
                    1|2) target=IntervalArithmetic ;;
                    3|4) target=IntervalExpression ;;
                    5) target=IntervalFacts ;;
                    *) target=IntervalVerdict ;;
                esac
                echo "$target" > "$tmp/$i.broken"
            done ;;
        radix_codec_rules)
            modules+=(RadixRangeWalk RadixCodec)
            for ((i=1; i<=count; i++)); do
                if (( i == 3 )); then target=RadixRangeWalk; else target=RadixCodec; fi
                echo "$target" > "$tmp/$i.broken"
            done ;;
        recursive_descent)
            modules+=(Descent DescentBounds DescentMove DescentCall DescentSymbols DescentWalk)
            for ((i=1; i<=count; i++)); do
                case "$i" in
                    1) target=Descent ;;
                    2) target=DescentBounds ;;
                    3) target=DescentCall ;;
                    4) target=DescentWalk ;;
                    *) exit 1 ;;
                esac
                echo "$target" > "$tmp/$i.broken"
            done ;;
        statement_terms)
            modules+=(StatementTermSyntax StatementTerms StatementTermGoal StatementTermLimit)
            for ((i=1; i<=count; i++)); do
                case "$i" in
                    1|10|11) target=StatementTermGoal ;;
                    *) target=StatementTerms ;;
                esac
                echo "$target" > "$tmp/$i.broken"
            done ;;
        statement_term_syntax)
            modules+=(StatementTerms StatementTermGoal)
            for ((i=1; i<=count; i++)); do echo StatementTerms > "$tmp/$i.broken"; done ;;
        structural_intern) modules+=(StructuralCache "$proof") ;;
        *) modules+=("$proof") ;;
    esac
    bash "$here/run_mutations.sh" "$tmp" "$unit.lean" "$proof" "${modules[@]}"
fi
if "$write"; then
    cp "$tmp/0.lean" "$here/$unit.lean"
fi
