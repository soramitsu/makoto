import IntegratedFootprint

/-! Overlap, completion, and exception postconditions from a prepared input. -/
namespace NiuePay.IntegratedOutcome
open IntegratedCursor IntegratedStage IntegratedStore IntegratedStream IntegratedMemory
     IntegratedAddresses IntegratedFootprint IntegratedStart
set_option autoImplicit false
set_option maxHeartbeats 8000000

def low (a : Addr) := (a.setWidth 56).toNat

def Fits (i : Input) : Prop :=
  low i.dst + extent i < 2^56 ∧ low i.src + extent i ≤ 2^56

theorem basePlus (a : Addr) (j : Nat) (ok : low a + j < 2^56) :
    low (plus a j) = low a + j := by
  change ((a + word j).setWidth 56).toNat = _
  rw [BitVec.setWidth_add _ _ (by decide),BitVec.toNat_add,
      BitVec.toNat_setWidth 56 (word j),word,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^56 by omega)]
  exact Nat.mod_eq_of_lt ok

theorem overlap (i : Input) (c : i.kind = .cpy) (ok : Fits i) :
    forward i = true ↔ low i.dst < low i.src ∧ low i.src < low i.dst + extent i := by
  have a := basePlus i.dst (extent i) ok.1
  unfold low plus word extent at a
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_add _ _ (by decide)] at a
  simp [forward,c,gt_iff_lt,BitVec.lt_def,a,low,extent]

theorem back (i : Input) : backwards (plan i) = !forward i := by
  unfold plan backwards prepare
  cases i.optionA <;> cases forward i <;> rfl

theorem copyOrder (i : Input) (c : i.kind = .cpy) (fit : Fits i) :
    Ordered (plan i) (start i) (rounds i) := by
  have ok : Valid i := by intro g; rw [c] at g; contradiction
  intro _ a ha b hb earlier alias
  rw [total_size i ok] at ha hb
  obtain ⟨df,sf⟩ := fit
  have eq := congrArg low alias
  simp only [start,basePlus i.dst a (by omega),basePlus i.src b (by omega)] at eq
  rw [Earlier,back] at earlier
  cases h : forward i
  · have e : ¬(low i.dst < low i.src ∧ low i.src < low i.dst + extent i) :=
      mt (overlap i c ⟨df,sf⟩).mpr (by simp [h])
    simp [h] at earlier
    omega
  · obtain ⟨a,b⟩ := (overlap i c ⟨df,sf⟩).mp h
    simp [h] at earlier
    omega

def main (i : Input) (byte : Byte) (flags : Tag) (err : Test) (fuel : Nat) (m : World) :=
  emitted (plan i) ⟨false,byte,flags⟩ (drive err) fuel (issued i (prepare i).total) m

theorem completeMain (i : Input) (ok : Valid i) (byte : Byte) (flags : Tag) (err : Test)
    (fuel : Nat) (enough : rounds i ≤ fuel) (m : World) :
    (∃ u, main i byte flags err fuel m = .returned u) ∨
      ∃ e u, main i byte flags err fuel m = .raised e u := by
  rw [main,← mainHead i ok]
  exact terminated _ _ _ (returns err) _ _ _ (good i ok) enough _

theorem raised (i : Input) (ok : Valid i) (byte : Byte) (flags : Tag) (err : Test)
    (fuel : Nat) (enough : rounds i ≤ fuel) (m u : World) (q : Request) :
    main i byte flags err fuel m = .raised q u ↔
    ∃ before rest : List Request,
      (logical (plan i) ⟨false,byte,flags⟩ (rounds i) (start i)).1 = before ++ q::rest ∧
      perform (drive err) before m = .returned u ∧ before.foldl execute m = u ∧
      err q u = true := by
  rw [main,prepared i ok _ _ _ _ enough,failed]

theorem returned (i : Input) (ok : Valid i) (byte : Byte) (flags : Tag) (err : Test)
    (fuel : Nat) (enough : rounds i ≤ fuel) (m u : World)
    (r : main i byte flags err fuel m = .returned u) :
    (∀ a, Outside i.dst (extent i) a →
        u.mem.data a = m.mem.data a ∧ u.mem.tags a = m.mem.tags a) ∧
    (i.kind ≠ .setg → u.mem.tags = m.mem.tags) ∧
    (i.kind = .setg → ∀ j < rounds i,
        u.mem.tags (plus i.dst (j*16)) = addressTag (plus i.dst (j*16))) ∧
    (Ordered (plan i) (start i) (rounds i) → ∀ j < extent i,
        u.mem.data (plus i.dst j) = if copy i.kind then m.mem.data (plus i.src j) else byte) := by
  rw [main,← mainHead i ok] at r
  rw [result _ _ _ _ _ (good i ok) enough _ _ _ r,← total_size i ok]
  exact ⟨fun _ off => frame _ _ (start i) _ rfl _ _ off,ordinary (plan i) _ _ _ _,
        fun g _ h => granules _ _ (start i) _ rfl (good i ok) g _ _ h,
        fun o _ h => bytes _ _ (start i) _ rfl (good i ok) o _ _ h⟩

#print axioms basePlus
#print axioms overlap
#print axioms back
#print axioms copyOrder
#print axioms completeMain
#print axioms raised
#print axioms returned
end NiuePay.IntegratedOutcome
