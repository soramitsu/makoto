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
native=$root/crates/kamotsu/src/native_proof
ukehi=$root/crates/ukehi/src
first=$native/lower.rs
second=/dev/null
key=${1-}
case "$key" in
    countdown_projection|countdown_emitted|countdown_guard_keys|countdown_occurrences|source_assumptions|carrier_defaults|assumption_ledger|loop_cut)
        exec bash "$here/runner/listing.sh" "$@" ;;
    recursive_descent) unit=DescentSource proof=- first=$ukehi/countdown/descent.rs ;;
    statement_frame) unit=StatementFrameSource proof=StatementFrame first=$ukehi/term.rs ;;
    statement_carriers) unit=StatementCarrierSource proof=StatementCarriers first=$ukehi/term.rs ;;
    scheduler|worklist_table) exec bash "$here/runner/worklist.sh" "$@" ;;
    range_rules) unit=IntervalSource proof=- first=$native/ranges.rs ;;
    radix_rules) unit=RadixMatchSource proof=RadixMatch first=$native/radix_equations.rs second=$native/instances.rs ;;
    radix_codec_rules) unit=RadixCodecSource proof=- first=$ukehi/footprint/prefix.rs second=$ukehi/footprint.rs ;;
    goal_connectives) unit=GoalConnectiveSource proof=GoalConnectives first=$ukehi/term.rs ;;
    well_formed_types) unit=WellFormedSource proof=WellFormedDomain first=$ukehi/render.rs ;;
    scoped_render|field_slice|vector_slice|intern_cases) exec bash "$here/runner/sources.sh" "$@" ;;
    binder_scope) unit=BinderSource proof=BinderScope first=$ukehi/term.rs ;;
    context_rules) unit=ContextSource proof=ContextSubstitution first=$native/context.rs ;;
    runtime_measure) unit=RuntimeMeasureSource proof=RuntimeMeasure first=$root/crates/makoto-interp/src/exec.rs ;;
    list_bounds) unit=IntervalReadSource proof=IntervalRead first=$native/ranges.rs ;;
    descent_goal) unit=MeasureSource proof=Measure first=$ukehi/symex.rs ;;
    radix_binders) unit=RadixBinderSource proof=RadixBinding first=$ukehi/defs.rs second=$native/radix_equations.rs ;;
    context_implications) unit=ContextImplicationSource proof=ContextImplication first=$native/context.rs second=$here/context_implication_probe.rs ;;
    guarded_sum) unit=GuardedSumSource proof=GuardedSum first=$ukehi/sum.rs second=$native/sums.rs ;;
    branch_goals) unit=BranchGoalSource proof=BranchGoal first=$ukehi/symex.rs ;;
    loop_goals) unit=LoopGoalSource proof=LoopGoal first=$ukehi/symex.rs second=$ukehi/symex/initialization.rs ;;
    structural_intern) unit=StructuralInternSource proof=StructuralControls ;;
    goal_inventory) unit=GoalInventorySource proof=GoalInventory first=$ukehi/enumerate.rs ;;
    initial_case) unit=InitialCaseSource proof=InitialCase ;;
    storage_columns) unit=StorageColumnsSource proof=StorageColumns ;;
    translate_roots) unit=TranslateRootsSource proof=TranslateRoots ;;
    direct_sequence) unit=DirectSequenceSource proof=DirectSequence ;;
    record_calls) unit=RecordCallSource proof=RecordCall first=$native/records.rs ;;
    direct_equality) unit=DirectEqualitySource proof=DirectEquality ;;
    mixed_compare) unit=MixedCompareSource proof=MixedCompare ;;
    binder_read) unit=BinderReadSource proof=BinderRead ;;
    pointwise_store) unit=PointwiseStoreSource proof=PointwiseStore first=$native/pointwise.rs ;;
    pointwise_ids) unit=PointwiseIdSource proof=PointwiseIds first=$native/pointwise.rs ;;
    pointwise_copy) unit=PointwiseCopySource proof=PointwiseCopy first=$ukehi/equations.rs second=$ukehi/unfold.rs ;;
    countdown_measure) unit=CountdownMeasureSource proof=CountdownMeasure first=$ukehi/countdown.rs ;;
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
    goal_connectives) { printf '\n'; cat "$ukehi/render.rs"; } >> "$tmp/first" ;;
    well_formed_types)
        {
            printf '\n'
            cat "$root/crates/makoto-core/src/ty.rs"
            printf '\n'
            cat "$root/crates/makoto-core/src/exec.rs"
        } >> "$tmp/first"
        ;;
    goal_inventory) { printf '\n'; cat "$ukehi/emit.rs"; } >> "$tmp/first" ;;
    descent_goal) { printf '\n'; cat "$ukehi/term.rs"; } >> "$tmp/first" ;;
    radix_binders)
        {
            printf '// END OF DEFS\n'
            cat "$ukehi/ground.rs"
            printf '// END OF GROUND\n'
            cat "$ukehi/unfold.rs"
            printf '// END OF UNFOLD\n'
            cat "$ukehi/equations.rs"
        } >> "$tmp/first"
        ;;
esac
cat "$second" > "$tmp/second"
extract() { "$LOWERING_AUDIT" "$tmp/rules" "$tmp/first" "$tmp/second" "$1" "$tmp/template"; }
extract 0 > "$tmp/0.lean"
if ! "$write"; then
    diff -u "$here/$unit.lean" "$tmp/0.lean"
fi
if [[ $key == context_implications ]]; then
    extract --probe > "$tmp/probe.rs"
    rustc --edition=2021 -Dwarnings "$tmp/probe.rs" -o "$tmp/probe"
    "$tmp/probe"
    echo 'Checked seven compiled Rust cases including two cap exits and an absent antecedent.'
fi
if "$declaration"; then
    {
        echo 'import audit.NativeProof.GuardedSum'
        cat "$root/crates/ukehi/tests/golden/ledger_sum/Defs.lean" "$here/lowering/LedgerSum.lean.in"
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
        loop_goals|goal_inventory|well_formed_types) extract --refusals ;;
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
        structural_intern) modules+=(StructuralCache "$proof") ;;
        *) modules+=("$proof") ;;
    esac
    bash "$here/run_mutations.sh" "$tmp" "$unit.lean" "$proof" "${modules[@]}"
fi
if "$write"; then
    cp "$tmp/0.lean" "$here/$unit.lean"
fi
