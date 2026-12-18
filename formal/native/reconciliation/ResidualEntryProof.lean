import ResidualEntry

namespace NiuePay.A64.Residual
open NiuePay.Batch NiuePay.Batch.DeltaLedger Adaptive Deferred
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option autoImplicit false

namespace Entry
def emptyCommit (len : Word) (s : Totals) : Totals :=
  {s with m := s.p + s.m + len - s.p,
          sh := 0 + s.sh + 0 + overflow 0 0 + overflow (0 + 0) s.sl,
          sl := 0 + 0 + s.sl,
          ch := 0 + s.ch + overflow 0 s.cl,
          cl := 0 + s.cl,
          wh := 0 + s.wh + overflow 0 s.wl,
          wl := 0 + s.wl}

def slowPath (len : Word) (s : Totals) : Option Adaptive.Stop :=
  if len = 0 then some (.done ⟨s, len, 0⟩)
  else some (.loop .checked 0 s)

def fastPath (len : Word) (s : Totals) (changes : Word) : Option Adaptive.Stop :=
  let regular := some (Adaptive.Stop.loop .regular 0 (initial s))
  if 1024 ≤ len.toNat then
    if 96 ≤ changes.toNat then some (.loop .mixed 0 (initial s)) else regular
  else if len = 0 then some (.done ⟨emptyCommit len s, len, 0⟩)
  else regular

def capacityPath (len : Word) (s : Totals) (changes : Word) : Option Adaptive.Stop :=
  let slow := slowPath len s
  let lim := ~~~len
  if lim < s.m then slow else
  if 131072 + s.sh.toNat < 2^64 then
    if 131072 + s.ch.toNat < 2^64 then
      if 131072 + s.wh.toNat < 2^64 then
        if lim < s.p then slow else
        if lim < s.qh then slow else
        if lim < s.ph then slow else fastPath len s changes
      else slow
    else slow
  else slow

def tree (n : Lengths) (s : Totals) (changes : Word) : Option Adaptive.Stop :=
  let bad := some (Adaptive.Stop.done ⟨s, 0, 7⟩)
  if n.kind >>> 16 = 0 then
  if n.scheduled = n.kind then
  if n.collected = n.kind then
  if n.waived = n.kind then
  if n.count = n.kind then
  if n.assessedCount = n.kind then
  if n.assessedFee = n.kind then
  if n.flags = n.kind then capacityPath n.flags s changes
  else bad else bad else bad else bad else bad else bad else bad else bad

end Entry

theorem entryLifted (n : Lengths) (s : Totals) (changes : Word) :
    entry n s changes = Entry.tree n s changes := by
  rfl

namespace Entry

private theorem shape (x : Word) : (x >>> 16 = 0) ↔ x.toNat ≤ 65535 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change x.toNat / 65536 = 0 ↔ _
  omega

private theorem high (x n : Word) : (~~~n) < x ↔ ¬ x ≤ top - n := by
  have le : n ≤ top := BitVec.le_def.mpr (Nat.le_of_lt_succ n.isLt)
  rw [BitVec.lt_def, BitVec.le_def, BitVec.toNat_not, BitVec.toNat_sub_of_le le]
  change 18446744073709551615 - n.toNat < x.toNat ↔ ¬ x.toNat ≤ 18446744073709551615 - n.toNat
  omega

private theorem room (x : Word) : 131072 + x.toNat < 2^64 ↔ x ≤ limit := by
  rw [BitVec.le_def]
  change _ ↔ x.toNat ≤ 18446744073709420543
  omega

private theorem chain {p q : Prop} [Decidable p] [Decidable q] (a b : Option Adaptive.Stop) :
    (if p then if q then a else b else b) = (if p ∧ q then a else b) := by
  by_cases h : p <;> simp [h]

private theorem emptyEq (s : Totals) : emptyCommit (0#64) s = s := by
  have zero (w : Word) : overflow (0#64) w = 0#64 := by simp [overflow]
  simp [emptyCommit, zero, BitVec.add_comm s.p s.m]
  rw [BitVec.add_sub_cancel]

theorem simplified (n : Lengths) (s : Totals) (changes : Word) :
    tree n s changes =
      if n.valid then
        if guardOK s n.flags then fastPath n.flags s changes else slowPath n.flags s
      else some (.done ⟨s, 0, 7⟩) := by
  simp only [tree, shape, capacityPath, high, room, ite_not, chain]
  rfl

theorem fastEq (n : Lengths) (s : Totals) (changes : Word) (nz : n.kind ≠ 0) :
    fastPath n.kind s changes =
      some (tag (mixed n changes) (.loop true 0 (initial s))) := by
  change n.kind ≠ 0#64 at nz
  by_cases size : 1024 ≤ n.kind.toNat <;> by_cases count : 96 ≤ changes.toNat <;>
    simp [fastPath, size, count, nz, mixed, tag, head]

end Entry

theorem entryEq (n : Lengths) (s : Totals) (changes : Word) :
    entry n s changes = some (Adaptive.tag (Adaptive.mixed n changes) (Deferred.entrySpec n s)) := by
  rw [entryLifted, Entry.simplified]
  by_cases valid : n.valid
  · have same : n.flags = n.kind := valid.2.2.2.2.2.2.2
    rw [if_pos valid, same, entrySpec, if_pos valid]
    by_cases zero : n.kind = 0
    · simp [zero, Entry.slowPath, Entry.fastPath, Entry.emptyEq, tag]
    · rw [if_neg zero]
      by_cases ok : guardOK s n.kind
      · rw [if_pos ok, if_pos ok, Entry.fastEq n s changes zero]
      · simp only [if_neg ok, Entry.slowPath, if_neg zero, tag, head]
        rfl
  · simp [entrySpec, valid, tag]

#print axioms entryLifted
#print axioms entryEq
end NiuePay.A64.Residual
