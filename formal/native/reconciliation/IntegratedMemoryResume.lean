import IntegratedMemoryExtracted

/-! Main and Epilogue with the same zero post-size, no zero-size exception,
    and both ill-formed-parameter choices false. Mismatch comes before the
    SETG checks. An accepted Epilogue always enters with an empty stage. -/
namespace NiuePay.IntegratedMemory
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Gate where
  | start (size : BitVec 64)
  | mismatch (wrongOption epilogue : Bool)
  | alignment
  deriving DecidableEq, Repr

def gate (k : Kind) (a e : Bool) (w : Writeback) : Gate :=
  if w.size = 0 then .start 0
  else if w.nzcv.getLsbD 1 = a then .mismatch true e
  else if e then .mismatch false true
  else if k = .setg ∧ (w.dst.toNat % 16 ≠ 0 ∨ w.size.toNat % 16 ≠ 0) then .alignment
  else .start w.size

theorem lowNibble (x : BitVec 64) : x &&& 15#64 = 0#64 ↔ x.toNat % 16 = 0 := by
  rw [←BitVec.toNat_inj,masked _ _ 4 (by decide)]
  rfl

theorem cFlag : ∀ x : BitVec 4,
    (((x >>> 1) &&& 1) == 1) = x.getLsbD 1 ∧ (((x >>> 1) &&& 1) == 0) = !x.getLsbD 1 := by
  decide

theorem signedZero (x : BitVec 64) : x.toInt = 0 ↔ x = 0 := by
  change x.toInt = (0#64).toInt ↔ x = 0#64
  rw [BitVec.toInt_inj]

theorem flagAgreement (i : Input) :
    (registers (prepare i)).nzcv.getLsbD 1 ≠ i.optionA := by
  simp only [prepare]
  cases i.optionA <;> cases forward i <;> simp [registers]

theorem sized (i : Input) (ok : Valid i) (g : i.kind = .setg) :
    (prepare i).total.toNat % 16 = 0 ∧
    ((prepare i).total ≠ 0 → (prepare i).dst.toNat % 16 = 0) := by
  obtain ⟨a,b⟩ := aligned i ok g
  have hs : (prepare i).total = limit i ∨ (prepare i).total = -(limit i) := by
    simp only [prepare]
    split <;> split <;> simp
  rcases hs with h | h
  · rw [h]
    exact ⟨a,b⟩
  · rw [h,BitVec.toNat_neg]
    refine ⟨by omega,fun hn => b (fun z => ?_)⟩
    simp [z] at hn

theorem mainEntry (i : Input) (ok : Valid i) :
    gate i.kind i.optionA false (registers (prepare i)) = .start (prepare i).total := by
  have good := flagAgreement i
  simp only [gate,good,Bool.false_eq_true,↓reduceIte]
  simp only [registers]
  split
  · rename_i h
    rw [h]
  · rename_i h
    split
    · rename_i bad
      obtain ⟨n,d⟩ := sized i ok bad.1
      exact False.elim (bad.2.elim (fun hd => hd (d h)) (fun hn => hn n))
    · rfl

theorem endEntry (k : Kind) (a : Bool) (w : Writeback) :
    gate k a true w = .start 0 ↔ w.size = 0 := by
  unfold gate
  split <;> simp_all
  split <;> simp

#print axioms lowNibble
#print axioms cFlag
#print axioms signedZero
#print axioms flagAgreement
#print axioms sized
#print axioms mainEntry
#print axioms endEntry
end NiuePay.IntegratedMemory
