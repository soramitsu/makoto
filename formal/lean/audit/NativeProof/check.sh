#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# Share each checked Makoto executable across all four stages.
here=$(pwd -P)/audit/NativeProof
. "$here/runner/build.sh"
if [[ -z ${LOWERING_AUDIT:-} ]]; then
    build_audit lowering
    LOWERING_AUDIT="$tmp/lowering/target/debug/lowering_audit"
fi
export LOWERING_AUDIT
if [[ -z ${OBSERVER_AUDIT:-} ]]; then
    build_audit observer
    OBSERVER_AUDIT="$tmp/observer/target/debug/observer_audit"
fi
export OBSERVER_AUDIT
if [[ -z ${OBSERVER_LOGS:-} ]]; then
    build_audit transport
    OBSERVER_LOGS="$tmp/transport/target/debug/observer_logs"
fi
export OBSERVER_LOGS
bash audit/NativeProof/check_group.sh <<'SOURCES'
bash audit/NativeProof/evidence_decoder.sh
bash audit/NativeProof/evidence_wire.sh --controls
python3 -B audit/NativeProof/selector_dispatch.py
bash audit/NativeProof/lowering.sh context_implications
bash audit/NativeProof/direct_constructor_refusal.sh
python3 -B audit/NativeProof/recursive_schemas.py
python3 -B audit/NativeProof/statement_operand_text.py
python3 -B audit/NativeProof/statement_terms.py
python3 -B audit/NativeProof/statement_term_syntax.py
python3 -B audit/NativeProof/host_matrix.py
bash audit/NativeProof/lowering.sh worklist_table
bash audit/NativeProof/lowering.sh initial_case
bash audit/NativeProof/lowering.sh scheduler
bash audit/NativeProof/lowering.sh storage_columns
bash audit/NativeProof/observer.sh prefix_source
bash audit/NativeProof/lowering.sh translate_roots
bash audit/NativeProof/observer.sh scalar_dag
bash audit/NativeProof/observer.sh affine_atom
bash audit/NativeProof/lowering.sh binder_read
bash audit/NativeProof/lowering.sh direct_sequence
bash audit/NativeProof/lowering.sh direct_equality
bash audit/NativeProof/lowering.sh structural_intern
python3 -B audit/NativeProof/ground_source.py --mutations
python3 -B audit/NativeProof/raw_ground.py --cases
bash audit/NativeProof/lowering.sh recursive_descent
bash audit/NativeProof/lowering.sh countdown_projection
bash audit/NativeProof/lowering.sh countdown_emitted
bash audit/NativeProof/lowering.sh countdown_measure
bash audit/NativeProof/lowering.sh context_rules
bash audit/NativeProof/lowering.sh binder_scope
bash audit/NativeProof/lowering.sh goal_inventory
bash audit/NativeProof/lowering.sh assumption_ledger
bash audit/NativeProof/lowering.sh source_assumptions
bash audit/NativeProof/lowering.sh carrier_defaults
bash audit/NativeProof/lowering.sh descent_goal
bash audit/NativeProof/lowering.sh runtime_measure
bash audit/NativeProof/lowering.sh guarded_sum
bash audit/NativeProof/lowering.sh range_rules
bash audit/NativeProof/splice_selection.sh --mutations
bash audit/NativeProof/lowering.sh vector_slice --mutations
bash audit/NativeProof/lowering.sh field_slice --mutations
bash audit/NativeProof/lowering.sh list_bounds
bash audit/NativeProof/lowering.sh record_calls
bash audit/NativeProof/lowering.sh branch_goals
bash audit/NativeProof/lowering.sh loop_goals
python3 -B audit/NativeProof/loop_cut.py
bash audit/NativeProof/lowering.sh pointwise_store
bash audit/NativeProof/lowering.sh pointwise_ids
bash audit/NativeProof/lowering.sh pointwise_copy
bash audit/NativeProof/lowering.sh radix_rules
bash audit/NativeProof/lowering.sh radix_binders
bash audit/NativeProof/lowering.sh radix_codec_rules
python3 -B audit/NativeProof/runtime_arithmetic.py
python3 -B audit/NativeProof/runtime_frames.py
python3 -B audit/NativeProof/runtime_rvalues.py
python3 -B audit/NativeProof/runtime_entry.py
python3 -B audit/NativeProof/runtime_refinement.py
SOURCES
lake build --wfail Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word
lake env bash audit/NativeProof/check_modules.sh
bash audit/NativeProof/check_group.sh <<'CASES'
bash audit/NativeProof/lowering.sh initial_case --mutations
bash audit/NativeProof/lowering.sh scheduler --mutations
lake env bash audit/NativeProof/observer.sh affine_atom --cases
lake env bash audit/NativeProof/direct_formula.sh --mutations
bash audit/NativeProof/lowering.sh binder_read --mutations
bash audit/NativeProof/lowering.sh direct_sequence --mutations
bash audit/NativeProof/lowering.sh direct_equality --mutations
lake env bash audit/NativeProof/mixed_declarations.sh --mutations
lake env bash audit/NativeProof/observer.sh mixed_integer
lake env bash audit/NativeProof/observer.sh mixed_compare --mutations --cases
lake env bash audit/NativeProof/observer.sh mixed_scalar_cases
lake env bash audit/NativeProof/observer.sh mixed_visit_limits
lake env bash audit/NativeProof/observer.sh scoped_visits --mutations
lake env bash audit/NativeProof/observer.sh mixed_partial_cases
lake env bash audit/NativeProof/observer.sh sparse_goal --mutations
lake env bash audit/NativeProof/observer.sh pruned_receipt
lake env python3 -B audit/NativeProof/linked_library_coverage.py --prove-all
lake env python3 -B audit/NativeProof/kvstore_controls.py --lean
CASES
# These fixtures build and independently reproduce executables with cc-macos-arm64/1.
if [[ "$(uname -s)-$(uname -m)" == Darwin-arm64 ]]; then
    MAKOTO_AUDIT_JOBS=1 bash audit/NativeProof/check_group.sh <<'FIXTURES'
python3 -B audit/NativeProof/source_assumption_cases.py
python3 -B audit/NativeProof/mixed_receipt.py
python3 -B audit/NativeProof/bounds_receipt.py
python3 -B audit/NativeProof/vector_slice_receipt.py
python3 -B audit/NativeProof/field_slice_receipt.py
python3 -B audit/NativeProof/branch_execution.py
python3 -B audit/NativeProof/loop_execution.py
python3 -B audit/NativeProof/loop_cut_cases.py
lake env python3 -B audit/NativeProof/symbolic_receipt.py
lake env python3 -B audit/NativeProof/parsed_assumptions.py
FIXTURES
fi
bash audit/NativeProof/check_group.sh <<'MUTATIONS'
lake env python3 -B audit/NativeProof/receipt_identity.py --controls
bash audit/NativeProof/lowering.sh structural_intern --mutations
bash audit/NativeProof/lowering.sh intern_cases --mutations
bash audit/NativeProof/observer.sh boolean_traversal --mutations
bash audit/NativeProof/observer.sh direct_let --mutations
bash audit/NativeProof/lowering.sh scoped_render --mutations
bash audit/NativeProof/lowering.sh storage_columns --mutations
bash audit/NativeProof/lowering.sh recursive_descent --mutations
bash audit/NativeProof/lowering.sh countdown_projection --mutations --compiled
bash audit/NativeProof/lowering.sh countdown_emitted --mutations --compiled
lake env bash audit/NativeProof/lowering.sh countdown_guard_keys
lake env bash audit/NativeProof/lowering.sh countdown_occurrences
bash audit/NativeProof/lowering.sh countdown_measure --mutations
bash audit/NativeProof/lowering.sh context_rules --mutations
bash audit/NativeProof/lowering.sh binder_scope --mutations
bash audit/NativeProof/lowering.sh goal_inventory --mutations
bash audit/NativeProof/lowering.sh assumption_ledger --mutations --compiled
bash audit/NativeProof/lowering.sh source_assumptions --mutations
bash audit/NativeProof/lowering.sh carrier_defaults --mutations --declarations
python3 -B audit/NativeProof/ground_source.py --big-proofs
bash audit/NativeProof/lowering.sh descent_goal --mutations
bash audit/NativeProof/lowering.sh runtime_measure --mutations
python3 -B audit/NativeProof/runtime_refinement.py --mutations
bash audit/NativeProof/lowering.sh guarded_sum --declaration --mutations
bash audit/NativeProof/lowering.sh range_rules --mutations
bash audit/NativeProof/lowering.sh list_bounds --mutations
bash audit/NativeProof/lowering.sh record_calls --mutations
bash audit/NativeProof/lowering.sh branch_goals --mutations
bash audit/NativeProof/lowering.sh loop_goals --mutations
python3 -B audit/NativeProof/loop_cut.py --mutations
bash audit/NativeProof/lowering.sh pointwise_store --mutations
bash audit/NativeProof/lowering.sh pointwise_ids --mutations
bash audit/NativeProof/lowering.sh pointwise_copy --mutations
bash audit/NativeProof/lowering.sh translate_roots --mutations
python3 -B audit/NativeProof/pointwise_publication.py --mutations
bash audit/NativeProof/lowering.sh radix_rules --mutations
bash audit/NativeProof/lowering.sh radix_binders --mutations
bash audit/NativeProof/lowering.sh radix_codec_rules --mutations
bash audit/NativeProof/evidence_decoder.sh --wire
lake env python3 -B audit/NativeProof/selector_dispatch.py --mutations
bash audit/NativeProof/lowering.sh context_implications --mutations
bash audit/NativeProof/direct_constructor_refusal.sh --mutations
lake env python3 -B audit/NativeProof/recursive_schemas.py --mutations
bash audit/NativeProof/evidence_read.sh
bash audit/NativeProof/canonical_strings.sh --mutations
bash audit/NativeProof/serde_certificate.sh --mutations
python3 -B audit/NativeProof/direct_closure.py --controls
python3 -B audit/NativeProof/statement_syntax.py --controls
bash audit/NativeProof/lowering.sh statement_carriers --mutations
python3 -B audit/NativeProof/statement_operand_text.py --mutations
bash audit/NativeProof/lowering.sh statement_frame --mutations
bash audit/NativeProof/lowering.sh goal_connectives --mutations
bash audit/NativeProof/lowering.sh well_formed_types --mutations
MUTATIONS
