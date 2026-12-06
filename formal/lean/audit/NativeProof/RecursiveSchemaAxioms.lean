import Lean
import audit.NativeProof.RecursiveSchemaCorpus
import audit.NativeProof.RecursiveSchemaShadow
import audit.NativeProof.RecursiveSchemaSigned
import audit.NativeProof.RecursiveSchemaSignedPrior

open Lean in
def checkRecursiveSchemaAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  unless (← getEnv).contains n do
    throwError "Missing theorem {n}"
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected assumption {a} in {n}"

run_cmd
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.assume_sound
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.descent_sound
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.walk_sound
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.admitted_descent
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.admitted_unique
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.admitted_domain
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.raw_descent
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.program_unique
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.callee_meaning
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.eval_laws
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.eval_cond
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.eval_isLocal
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.groups_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.groups_div1_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.groups_div1_unsolvable
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.groups_meaning
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.word_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.word_increment_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.zeroed_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.zeroed_unordered_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.zeroed_meaning
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.crc_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.crc_suffix_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.bits_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.crc_layered
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.crc_program
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.crc_keeps_bits
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.sum_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.sum_suffix_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.admit
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.reject
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.ancestors_of_scoped
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.admitted_accepts
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.shadow_accepted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.shadow_unscoped
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.shadow_binder_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.shadow_accepts
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.shadow_not_unique
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.nested_accepted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.nested_unscoped
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.nested_binder_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.nested_accepts
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.nested_distinct_rejected
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.all_admitted
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_payload_groups
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_frame_word
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_sha2_zeroed
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_literal_crc
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_literal_bits
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSigned.rejected_simdutf8_walk
  checkRecursiveSchemaAxioms `NativeProof.RecursiveSchemas.RecursiveSchemaSignedPrior.all_admitted
