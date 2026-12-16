import DeferredPublish

/-! Entry, including both zero-length exits. -/
namespace NiuePay.A64.Deferred
open NiuePay.Batch
open NiuePay.Batch.DeltaLedger (guardOK initial publish limit)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private def toFast (n : Lengths) (s : Totals) : Option Stop :=
  if n.kind = 0 then some (.done ⟨successWords s (initial s) n.kind, n.kind, 0⟩)
  else some (.fast 0 (initial s) (reserve s) (-(s.p+s.m)))

private def toSlow (n : Lengths) (s : Totals) : Option Stop :=
  if n.kind = 0 then some (.done ⟨s, n.kind, 0⟩) else some (.slow 0 s)

-- Keep the large shifted immediate symbolic during instruction reduction.
-- The equality below pins all three CMNs to their decoded operands.
private def program (k pc : Nat) : Option Op :=
  if pc = 54 then some (.cmnImm 17 k)
  else if pc = 56 then some (.cmnImm 27 k)
  else if pc = 58 then some (.cmnImm 12 k)
  else llvm[pc]?

private theorem original : code = program 131072 := by
  funext pc
  rw [codeEq, program]
  split <;> first | subst pc; rfl | skip
  split <;> first | subst pc; rfl | skip
  split <;> first | subst pc; rfl | rfl

private theorem lifted (k : Nat) (n : Lengths) (s : Totals) :
    enter (program k) n s =
      let bad := some (Stop.done ⟨s, 0, 7⟩)
      let slow := toSlow n s
      let lim := BitVec.not n.kind
      if n.kind >>> 16 = 0 then
      if n.scheduled = n.kind then
      if n.collected = n.kind then
      if n.waived = n.kind then
      if n.count = n.kind then
      if n.assessedCount = n.kind then
      if n.assessedFee = n.kind then
      if n.flags = n.kind then
      if lim < s.m then slow else
      if ¬s.sh.toNat + (BitVec.ofNat 64 k).toNat < 2^64 then slow else
      if ¬s.ch.toNat + (BitVec.ofNat 64 k).toNat < 2^64 then slow else
      if ¬s.wh.toNat + (BitVec.ofNat 64 k).toNat < 2^64 then slow else
      if lim < s.p then slow else
      if lim < s.qh then slow else
      if lim < s.ph then slow else toFast n s
      else bad else bad else bad else bad else bad else bad else bad else bad := by
  rfl

private theorem shape (x : Word) : (x >>> 16 = 0) ↔ x.toNat ≤ 65535 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change x.toNat / 65536 = 0 ↔ _
  omega

private theorem high (x n : Word) : BitVec.not n < x ↔ ¬ x ≤ top - n := by
  have le : n ≤ top := BitVec.le_def.mpr (Nat.le_of_lt_succ n.isLt)
  change (~~~n) < x ↔ ¬ x ≤ top - n
  rw [BitVec.lt_def, BitVec.le_def, BitVec.toNat_not, BitVec.toNat_sub_of_le le]
  change 18446744073709551615 - n.toNat < x.toNat ↔ ¬ x.toNat ≤ 18446744073709551615 - n.toNat
  omega

private theorem room (x : Word) : x.toNat + 131072 < 2^64 ↔ x ≤ limit := by
  rw [BitVec.le_def]
  change _ ↔ x.toNat ≤ 18446744073709420543
  omega

private theorem chain {p q : Prop} [Decidable p] [Decidable q] (a b : Option Stop) :
    (if p then if q then a else b else b) = (if p ∧ q then a else b) := by
  by_cases h : p <;> simp [h]

private theorem empty (s : Totals) : successWords s (initial s) 0 = s := by
  have zero (w : Word) : bit 0 w = 0 := by
    rw [bitEq, if_pos]
    change 0 + w.toNat < 2^64
    omega
  have remove (w : Word) : bit (0#64) w = 0#64 := zero w
  simp [successWords, initial, remove, BitVec.add_comm s.p s.m]
  rw [BitVec.add_sub_cancel]

theorem entryEq (n : Lengths) (s : Totals) :
    enter code n s = some (pack s (entrySpec n s)) := by
  rw [original, lifted]
  have amount : (BitVec.ofNat 64 131072).toNat = 131072 := by decide
  simp only [shape, high, amount, room, ite_not, chain]
  change (if n.valid then (if guardOK s n.kind then toFast n s else toSlow n s)
          else some (.done ⟨s, 0, 7⟩)) = _
  by_cases valid : n.valid
  · rw [if_pos valid]
    by_cases zero : n.kind = 0
    · simp only [entrySpec, if_pos valid, toFast, toSlow, zero, if_true, empty, pack, ite_self]
    · by_cases ok : guardOK s n.kind
      · simp only [entrySpec, if_pos valid, if_neg zero, if_pos ok, toFast, pack, initial]
        simp
      · simp only [entrySpec, if_pos valid, if_neg zero, if_neg ok, toSlow, pack]
  · simp [entrySpec, valid, pack]

#print axioms entryEq
end NiuePay.A64.Deferred
