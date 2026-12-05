#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 -B audit/NativeProof/evidence_decoder.py
python3 -B audit/NativeProof/host_matrix.py
python3 -B audit/NativeProof/worklist_table.py
python3 -B audit/NativeProof/prefix_source.py
python3 -B audit/NativeProof/scalar_dag.py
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
python3 -B audit/NativeProof/carrier_defaults.py
python3 -B audit/NativeProof/descent_goal.py
python3 -B audit/NativeProof/runtime_measure.py
python3 -B audit/NativeProof/guarded_sum.py
python3 -B audit/NativeProof/range_rules.py
python3 -B audit/NativeProof/list_bounds.py
python3 -B audit/NativeProof/record_calls.py
python3 -B audit/NativeProof/branch_goals.py
python3 -B audit/NativeProof/loop_goals.py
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
lake build --wfail Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word
lake env python3 -B audit/NativeProof/check_modules.py
python3 -B audit/NativeProof/recursive_descent.py --mutations
python3 -B audit/NativeProof/countdown_projection.py --mutations --compiled
python3 -B audit/NativeProof/countdown_emitted.py --mutations --compiled
python3 -B audit/NativeProof/countdown_measure.py --mutations
python3 -B audit/NativeProof/context_rules.py --mutations
python3 -B audit/NativeProof/binder_scope.py --mutations
python3 -B audit/NativeProof/goal_inventory.py --mutations
python3 -B audit/NativeProof/assumption_ledger.py --mutations --compiled
python3 -B audit/NativeProof/carrier_defaults.py --mutations --declarations
python3 -B audit/NativeProof/descent_goal.py --mutations
python3 -B audit/NativeProof/runtime_measure.py --mutations
python3 -B audit/NativeProof/guarded_sum.py --declaration --mutations
python3 -B audit/NativeProof/range_rules.py --mutations
python3 -B audit/NativeProof/list_bounds.py --mutations
python3 -B audit/NativeProof/record_calls.py --mutations
python3 -B audit/NativeProof/branch_goals.py --mutations
python3 -B audit/NativeProof/loop_goals.py --mutations
python3 -B audit/NativeProof/pointwise_store.py --mutations
python3 -B audit/NativeProof/pointwise_ids.py --mutations
python3 -B audit/NativeProof/pointwise_copy.py --mutations
python3 -B audit/NativeProof/pointwise_publication.py --mutations
python3 -B audit/NativeProof/radix_rules.py --mutations
python3 -B audit/NativeProof/radix_binders.py --mutations
python3 -B audit/NativeProof/radix_codec_rules.py --mutations
python3 -B audit/NativeProof/evidence_decoder.py --wire
