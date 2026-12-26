#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# Independent commands can share a worker limit with check_modules.py.
python3 -B audit/NativeProof/check_group.py <<'SOURCES'
python3 -B audit/NativeProof/evidence_decoder.py
python3 -B audit/NativeProof/evidence_wire.py --controls
python3 -B audit/NativeProof/selector_dispatch.py
python3 -B audit/NativeProof/context_implications.py
python3 -B audit/NativeProof/direct_constructor_refusal.py
python3 -B audit/NativeProof/recursive_schemas.py
python3 -B audit/NativeProof/statement_operand_text.py
python3 -B audit/NativeProof/statement_terms.py
python3 -B audit/NativeProof/statement_term_syntax.py
python3 -B audit/NativeProof/host_matrix.py
python3 -B audit/NativeProof/worklist_table.py
python3 -B audit/NativeProof/initial_case.py
python3 -B audit/NativeProof/scheduler.py
python3 -B audit/NativeProof/storage_columns.py
python3 -B audit/NativeProof/prefix_source.py
python3 -B audit/NativeProof/translate_roots.py
python3 -B audit/NativeProof/scalar_dag.py
python3 -B audit/NativeProof/affine_atom.py
python3 -B audit/NativeProof/binder_read.py
python3 -B audit/NativeProof/direct_sequence.py
python3 -B audit/NativeProof/direct_equality.py
python3 -B audit/NativeProof/structural_intern.py
python3 -B audit/NativeProof/ground_source.py --mutations
python3 -B audit/NativeProof/raw_ground.py --cases
python3 -B audit/NativeProof/recursive_descent.py
python3 -B audit/NativeProof/countdown_projection.py
python3 -B audit/NativeProof/countdown_emitted.py
python3 -B audit/NativeProof/countdown_measure.py
python3 -B audit/NativeProof/context_rules.py
python3 -B audit/NativeProof/binder_scope.py
python3 -B audit/NativeProof/goal_inventory.py
python3 -B audit/NativeProof/assumption_ledger.py
python3 -B audit/NativeProof/source_assumptions.py
python3 -B audit/NativeProof/carrier_defaults.py
python3 -B audit/NativeProof/descent_goal.py
python3 -B audit/NativeProof/runtime_measure.py
python3 -B audit/NativeProof/guarded_sum.py
python3 -B audit/NativeProof/range_rules.py
python3 -B audit/NativeProof/splice_selection.py --mutations
python3 -B audit/NativeProof/vector_slice.py --mutations
python3 -B audit/NativeProof/field_slice.py --mutations
python3 -B audit/NativeProof/list_bounds.py
python3 -B audit/NativeProof/record_calls.py
python3 -B audit/NativeProof/branch_goals.py
python3 -B audit/NativeProof/loop_goals.py
python3 -B audit/NativeProof/loop_cut.py
python3 -B audit/NativeProof/pointwise_store.py
python3 -B audit/NativeProof/pointwise_ids.py
python3 -B audit/NativeProof/pointwise_copy.py
python3 -B audit/NativeProof/radix_rules.py
python3 -B audit/NativeProof/radix_binders.py
python3 -B audit/NativeProof/radix_codec_rules.py
python3 -B audit/NativeProof/runtime_arithmetic.py
python3 -B audit/NativeProof/runtime_frames.py
python3 -B audit/NativeProof/runtime_rvalues.py
python3 -B audit/NativeProof/runtime_entry.py
python3 -B audit/NativeProof/runtime_refinement.py
SOURCES
lake build --wfail Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word
lake env python3 -B audit/NativeProof/check_modules.py
python3 -B audit/NativeProof/check_group.py <<'CASES'
python3 -B audit/NativeProof/initial_case.py --mutations
python3 -B audit/NativeProof/scheduler.py --mutations
lake env python3 -B audit/NativeProof/affine_atom.py --cases
lake env python3 -B audit/NativeProof/direct_formula.py --mutations
python3 -B audit/NativeProof/binder_read.py --mutations
python3 -B audit/NativeProof/direct_sequence.py --mutations
python3 -B audit/NativeProof/direct_equality.py --mutations
lake env python3 -B audit/NativeProof/mixed_declarations.py --mutations
lake env python3 -B audit/NativeProof/mixed_integer.py
lake env python3 -B audit/NativeProof/mixed_compare.py --mutations --cases
lake env python3 -B audit/NativeProof/mixed_scalar_cases.py
lake env python3 -B audit/NativeProof/mixed_visit_limits.py
lake env python3 -B audit/NativeProof/scoped_visits.py --mutations
lake env python3 -B audit/NativeProof/mixed_partial_cases.py
lake env python3 -B audit/NativeProof/sparse_goal.py --mutations
lake env python3 -B audit/NativeProof/pruned_receipt.py
lake env python3 -B audit/NativeProof/linked_library_coverage.py --prove-all
lake env python3 -B audit/NativeProof/kvstore_controls.py --lean
CASES
# These fixtures build and independently reproduce executables with cc-macos-arm64/1.
if [[ "$(uname -s)-$(uname -m)" == Darwin-arm64 ]]; then
    MAKOTO_AUDIT_JOBS=1 python3 -B audit/NativeProof/check_group.py <<'FIXTURES'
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
python3 -B audit/NativeProof/check_group.py <<'MUTATIONS'
lake env python3 -B audit/NativeProof/receipt_identity.py --controls
python3 -B audit/NativeProof/structural_intern.py --mutations
python3 -B audit/NativeProof/intern_cases.py --mutations
python3 -B audit/NativeProof/boolean_traversal.py --mutations
python3 -B audit/NativeProof/direct_let.py --mutations
python3 -B audit/NativeProof/scoped_render.py --mutations
python3 -B audit/NativeProof/storage_columns.py --mutations
python3 -B audit/NativeProof/recursive_descent.py --mutations
python3 -B audit/NativeProof/countdown_projection.py --mutations --compiled
python3 -B audit/NativeProof/countdown_emitted.py --mutations --compiled
lake env python3 -B audit/NativeProof/countdown_guard_keys.py
lake env python3 -B audit/NativeProof/countdown_occurrences.py
python3 -B audit/NativeProof/countdown_measure.py --mutations
python3 -B audit/NativeProof/context_rules.py --mutations
python3 -B audit/NativeProof/binder_scope.py --mutations
python3 -B audit/NativeProof/goal_inventory.py --mutations
python3 -B audit/NativeProof/assumption_ledger.py --mutations --compiled
python3 -B audit/NativeProof/source_assumptions.py --mutations
python3 -B audit/NativeProof/carrier_defaults.py --mutations --declarations
python3 -B audit/NativeProof/ground_source.py --big-proofs
python3 -B audit/NativeProof/descent_goal.py --mutations
python3 -B audit/NativeProof/runtime_measure.py --mutations
python3 -B audit/NativeProof/runtime_refinement.py --mutations
python3 -B audit/NativeProof/guarded_sum.py --declaration --mutations
python3 -B audit/NativeProof/range_rules.py --mutations
python3 -B audit/NativeProof/list_bounds.py --mutations
python3 -B audit/NativeProof/record_calls.py --mutations
python3 -B audit/NativeProof/branch_goals.py --mutations
python3 -B audit/NativeProof/loop_goals.py --mutations
python3 -B audit/NativeProof/loop_cut.py --mutations
python3 -B audit/NativeProof/pointwise_store.py --mutations
python3 -B audit/NativeProof/pointwise_ids.py --mutations
python3 -B audit/NativeProof/pointwise_copy.py --mutations
python3 -B audit/NativeProof/translate_roots.py --mutations
python3 -B audit/NativeProof/pointwise_publication.py --mutations
python3 -B audit/NativeProof/radix_rules.py --mutations
python3 -B audit/NativeProof/radix_binders.py --mutations
python3 -B audit/NativeProof/radix_codec_rules.py --mutations
python3 -B audit/NativeProof/evidence_decoder.py --wire
lake env python3 -B audit/NativeProof/selector_dispatch.py --mutations
python3 -B audit/NativeProof/context_implications.py --mutations
python3 -B audit/NativeProof/direct_constructor_refusal.py --mutations
lake env python3 -B audit/NativeProof/recursive_schemas.py --mutations
python3 -B audit/NativeProof/evidence_read.py
python3 -B audit/NativeProof/canonical_strings.py --mutations
python3 -B audit/NativeProof/serde_certificate.py --mutations
python3 -B audit/NativeProof/direct_closure.py --controls
python3 -B audit/NativeProof/statement_syntax.py --controls
python3 -B audit/NativeProof/statement_carriers.py --mutations
python3 -B audit/NativeProof/statement_operand_text.py --mutations
python3 -B audit/NativeProof/statement_frame.py --mutations
python3 -B audit/NativeProof/goal_connectives.py --mutations
python3 -B audit/NativeProof/well_formed_types.py --mutations
MUTATIONS
