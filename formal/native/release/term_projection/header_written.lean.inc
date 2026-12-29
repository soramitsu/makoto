import HeaderSlotLAYOUT_PATHCandidate
import HeaderWriterModel
import HeaderWordStore
import Std.Tactic.BVDecide
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
namespace WrittenLAYOUT_PATH
open Norito.Release.HeaderWriter
def observeWith (write : BitVec 64 → BitVec 64 → BitVec 8 → BitVec 8) NATIVE_BINDERS (p : BitVec 64) (old : BitVec 8) : BitVec 8 :=
WRITTEN_BODY
def expectedWord (v j : BitVec 64) (b : BitVec 8) := if j-23 < (8 : BitVec 64) then (v >>> ((j-23)*8)).setWidth 8 else b
def observed NATIVE_BINDERS := observeWith (fun v j b => (HeaderWordStore.run capacity v j b).2) NATIVE_ARGUMENTS
theorem nativeByte NATIVE_BINDERS (p : BitVec 64) (old : BitVec 8) (h : HeaderSlotLAYOUT_PATH.domain NATIVE_ARGUMENTS = true) :
    observeWith expectedWord NATIVE_ARGUMENTS p old = specByte layout start payload schemaBytes (p-out) old := by
  unfold HeaderSlotLAYOUT_PATH.domain at h
  unfold observeWith expectedWord specByte
  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 300})
theorem joined NATIVE_BINDERS (p : BitVec 64) (old : BitVec 8) (h : HeaderSlotLAYOUT_PATH.domain NATIVE_ARGUMENTS = true) :
    observed NATIVE_ARGUMENTS p old = coreByte layout.toNat start.toNat payload (atSchema schemaBytes) (p-out).toNat old ∧
    HeaderSlotLAYOUT_PATH.guards NATIVE_ARGUMENTS = true ∧ (HeaderSlotLAYOUT_PATH.windows NATIVE_ARGUMENTS).all (HeaderSlotLAYOUT_PATH.fits out capacity) = true := by
  have ok : 40 ≤ start.toNat := by
    unfold HeaderSlotLAYOUT_PATH.domain at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have lo : (40 : BitVec 64) ≤ start := by grind
    exact lo
  have enough : (40 : BitVec 64) ≤ capacity := by
    unfold HeaderSlotLAYOUT_PATH.domain at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.le_trans (show (40 : BitVec 64) ≤ start by grind) (show start ≤ capacity by grind)
  have word : (fun v j b => (HeaderWordStore.run capacity v j b).2) = expectedWord := by
    funext v j b; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (HeaderWordStore.normal capacity v j b enough)).2
  unfold observed; rw [word]
  exact ⟨(nativeByte NATIVE_ARGUMENTS p old h).trans (spec_source _ _ _ _ _ _ ok), HeaderSlotLAYOUT_PATH.checked NATIVE_ARGUMENTS h⟩
end WrittenLAYOUT_PATH
namespace WrittenLAYOUT_PATH.Audit
AXIOM_AUDIT
run_cmd checkCoreAxioms `WrittenLAYOUT_PATH.nativeByte true
end WrittenLAYOUT_PATH.Audit
