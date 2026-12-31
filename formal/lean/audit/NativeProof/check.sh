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
if [[ -z ${RUNTIME_ARITHMETIC:-} ]]; then
    build_audit runtime_arithmetic
    RUNTIME_ARITHMETIC="$tmp/runtime_arithmetic/target/debug/runtime_arithmetic"
fi
export RUNTIME_ARITHMETIC
if [[ -z ${RUNTIME_RVALUES:-} ]]; then
    build_audit runtime_rvalues
    RUNTIME_RVALUES="$tmp/runtime_rvalues/target/debug/runtime_rvalues"
fi
export RUNTIME_RVALUES
if [[ -z ${RUNTIME_FRAMES:-} ]]; then
    build_audit runtime_frames
    RUNTIME_FRAMES="$tmp/runtime_frames/target/debug/runtime_frames"
fi
export RUNTIME_FRAMES
if [[ -z ${RUNTIME_REFINEMENT:-} ]]; then
    build_audit runtime_refinement
    RUNTIME_REFINEMENT="$tmp/runtime_refinement/target/debug/runtime_refinement"
fi
export RUNTIME_REFINEMENT
if [[ -z ${RECURSIVE_SCHEMAS:-} ]]; then
    build_audit recursive_schemas
    RECURSIVE_SCHEMAS="$tmp/recursive_schemas/target/debug/recursive_schemas"
fi
export RECURSIVE_SCHEMAS
if [[ -z ${STATEMENT_OPERANDS:-} ]]; then
    build_audit statement_operands
    STATEMENT_OPERANDS="$tmp/statement_operands/target/debug/statement_operands"
fi
export STATEMENT_OPERANDS
if [[ -z ${RUST_SOURCES:-} ]]; then
    build_audit rust_sources
    RUST_SOURCES="$tmp/rust_sources/target/debug/rust_sources"
fi
export RUST_SOURCES
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    build_audit receipt_identity
    RECEIPT_IDENTITY="$tmp/receipt_identity/target/debug/receipt_identity"
fi
export RECEIPT_IDENTITY
# The production programs and their observers, for all stages as well.
root=$(CDPATH='' cd ../.. && pwd -P)
work=$tmp
. "$here/production/tools.sh"
production_makotoc
production_emitter
production_observer canonical_strings CANONICAL_STRINGS
production_observer equations EQUATIONS
production_observer execution EXECUTION_OBSERVER
production_observer ground GROUND_OBSERVER
production_observer layouts LAYOUT_OBSERVER
production_observer linked_store LINKED_STORE
bash audit/NativeProof/check_group.sh <<'SOURCES'
bash audit/NativeProof/evidence_decoder.sh
bash audit/NativeProof/evidence_wire.sh --controls
bash audit/NativeProof/selector_dispatch.sh
bash audit/NativeProof/lowering.sh context_implications
bash audit/NativeProof/direct_constructor_refusal.sh
bash audit/NativeProof/recursive_schemas.sh
bash audit/NativeProof/recursive_schema_corpus/test.sh
bash audit/NativeProof/emitted_domains/test.sh
bash audit/NativeProof/kernel_model/test.sh
bash audit/NativeProof/scalar_sources/test.sh
bash audit/NativeProof/direct_receipts/test.sh
bash audit/NativeProof/selected_sources/test.sh
bash audit/NativeProof/paired_sources/test.sh
bash audit/NativeProof/echo_trace/test.sh
bash audit/NativeProof/statement_operands.sh
bash audit/NativeProof/statement_operand_text.sh
bash audit/NativeProof/statement_terms.sh
bash audit/NativeProof/statement_term_syntax.sh
bash audit/NativeProof/host_matrix.sh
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
bash audit/NativeProof/ground_source.sh --mutations
bash audit/NativeProof/raw_ground.sh --cases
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
bash audit/NativeProof/loop_cut.sh
bash audit/NativeProof/lowering.sh pointwise_store
bash audit/NativeProof/lowering.sh pointwise_ids
bash audit/NativeProof/lowering.sh pointwise_copy
bash audit/NativeProof/lowering.sh radix_rules
bash audit/NativeProof/lowering.sh radix_binders
bash audit/NativeProof/lowering.sh radix_codec_rules
bash audit/NativeProof/runtime_arithmetic.sh
bash audit/NativeProof/runtime_frames.sh
bash audit/NativeProof/runtime_rvalues.sh
bash audit/NativeProof/runtime_entry.sh
bash audit/NativeProof/runtime_refinement.sh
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
lake env bash audit/NativeProof/direct_constructor_sequence/test.sh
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
lake env bash audit/NativeProof/linked_library_coverage.sh --prove-all
lake env bash audit/NativeProof/kvstore_controls.sh --lean
CASES
# These fixtures build and independently reproduce executables with cc-macos-arm64/1.
if [[ "$(uname -s)-$(uname -m)" == Darwin-arm64 ]]; then
    MAKOTO_AUDIT_JOBS=1 bash audit/NativeProof/check_group.sh <<'FIXTURES'
bash audit/NativeProof/source_assumption_cases.sh
bash audit/NativeProof/mixed_receipt.sh
bash audit/NativeProof/bounds_receipt.sh
bash audit/NativeProof/vector_slice_receipt.sh
bash audit/NativeProof/field_slice_receipt.sh
bash audit/NativeProof/branch_execution.sh
bash audit/NativeProof/loop_execution.sh
bash audit/NativeProof/loop_cut_cases.sh
lake env bash audit/NativeProof/symbolic_receipt.sh
lake env bash audit/NativeProof/parsed_assumptions.sh
FIXTURES
fi
bash audit/NativeProof/check_group.sh <<'MUTATIONS'
lake env bash audit/NativeProof/receipt_identity.sh --controls
bash audit/NativeProof/closed_test_receipt.sh --controls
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
bash audit/NativeProof/ground_source.sh --big-proofs
bash audit/NativeProof/lowering.sh descent_goal --mutations
bash audit/NativeProof/lowering.sh runtime_measure --mutations
bash audit/NativeProof/runtime_refinement.sh --mutations
bash audit/NativeProof/lowering.sh guarded_sum --declaration --mutations
bash audit/NativeProof/lowering.sh range_rules --mutations
bash audit/NativeProof/lowering.sh list_bounds --mutations
bash audit/NativeProof/lowering.sh record_calls --mutations
bash audit/NativeProof/lowering.sh branch_goals --mutations
bash audit/NativeProof/lowering.sh loop_goals --mutations
bash audit/NativeProof/loop_cut.sh --mutations
bash audit/NativeProof/lowering.sh pointwise_store --mutations
bash audit/NativeProof/lowering.sh pointwise_ids --mutations
bash audit/NativeProof/lowering.sh pointwise_copy --mutations
bash audit/NativeProof/lowering.sh translate_roots --mutations
bash audit/NativeProof/pointwise_publication.sh --mutations
bash audit/NativeProof/lowering.sh radix_rules --mutations
bash audit/NativeProof/lowering.sh radix_binders --mutations
bash audit/NativeProof/lowering.sh radix_codec_rules --mutations
lake env bash audit/NativeProof/radix_publication.sh --package audit/NativeProof/radix_publication/fixture --mutations
bash audit/NativeProof/evidence_decoder.sh --wire
lake env bash audit/NativeProof/selector_dispatch.sh --mutations
bash audit/NativeProof/lowering.sh context_implications --mutations
bash audit/NativeProof/direct_constructor_refusal.sh --mutations
lake env bash audit/NativeProof/recursive_schemas.sh --mutations
bash audit/NativeProof/evidence_read.sh
bash audit/NativeProof/canonical_strings.sh --mutations
bash audit/NativeProof/serde_certificate.sh --mutations
bash audit/NativeProof/direct_closure.sh --controls
bash audit/NativeProof/statement_syntax.sh --controls
lake env bash audit/NativeProof/receipt_identity/test.sh
bash audit/NativeProof/lowering.sh statement_carriers --mutations
bash audit/NativeProof/statement_operands.sh --mutations
bash audit/NativeProof/statement_operand_text.sh --mutations
lake env bash audit/NativeProof/statement_terms.sh --mutations
lake env bash audit/NativeProof/statement_term_syntax.sh --mutations
bash audit/NativeProof/lowering.sh statement_frame --mutations
bash audit/NativeProof/lowering.sh goal_connectives --mutations
bash audit/NativeProof/lowering.sh well_formed_types --mutations
MUTATIONS
