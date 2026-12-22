import ChainInvoke

/-! One independent allocation grant controls one entire call site.
Both branches leave the option and box empty, and preserve all caller
slots other than roots and the six range temporaries. -/
namespace Makoto.S1.Chain

private theorem index_slot {s : Frame} {j k : Nat} (idx : index s j = some k) :
    ∃ n : Int, s j = some (.num .usize n) := by
  unfold index at idx
  split at idx
  · exact ⟨_,by assumption⟩
  · contradiction

private theorem checked_slot {g : Call} {s : Frame} {j dst k : Nat} (ok : Checked g s dst k)
    (lo : dst+2 ≤ j) (hi : j < dst+8) : ∃ n : Int, s j = some (.num .usize n) := by
  have cases : j = dst+2 ∨ j = dst+3 ∨ j = dst+4 ∨ j = dst+5 ∨
      j = dst+6 ∨ j = dst+7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact index_slot ok.left.1
  · exact index_slot ok.left.2
  · exact index_slot ok.shared.1
  · exact index_slot ok.shared.2
  · exact index_slot ok.right.1
  · exact index_slot ok.right.2

theorem Call.step_with_locals {g : Call} {a : Roots} {sizes : Nat → Nat} {k src dst limit : Nat}
    {s : Frame} {x : Int} (site : Nat) (grant : Bool) (base : State sizes s a)
    (cursor : s src = some (.num .usize k)) (byte : s 4 = some (.num .u8 x))
    (early : src < dst) (far : 4 < dst) (small : ∀ i, i < 3 → sizes i < 2^64)
    (ord : g.Ordered) (fits : g.Fits sizes limit) (inside : k < limit)
    (empty : s dst = none ∧ s (dst+1) = none) :
    ∃ t, g.step site src dst s grant = some t ∧ State sizes t (g.changed a k x grant) ∧
      (∀ j, 2 < j → (j < dst ∨ dst+8 ≤ j) → t j = s j) ∧ t dst = none ∧ t (dst+1) = none ∧
      (∀ j, 2 < j → t j = s j ∨ ∃ n : Int, t j = some (.num .usize n)) := by
  obtain ⟨yes,no⟩ := allocate_ok byte empty
  cases grant
  · exact ⟨s,by simp [step,no],base,fun _ _ _ => rfl,empty.1,empty.2,fun _ _ => .inl rfl⟩
  let v := setSlot s (dst+1) (some (.box (.num .u8 x)))
  have same (j : Nat) (off : j ≠ dst+1) : v j = s j := slot_frame _ _ off
  have stored : State sizes v a := base.agree fun _ _ => same _ (by omega)
  obtain ⟨u,run,checked,f⟩ := bounds_ok site stored ((same src (by omega)).trans cursor)
    early small ord fits inside
  have pack : u (dst+1) = some (.box (.num .u8 x)) := (f _ (by omega)).trans (if_pos rfl)
  have ranged : State sizes u a := stored.agree fun _ _ => f _ (by omega)
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,fixed,gone⟩ :=
    invoke_ok ranged checked pack far ord fits inside
  refine ⟨t,?_,state,?_,?_,gone,?_⟩
  · unfold v at run
    simp [step,yes,run,call]
  · intro j gt off
    rw [fixed j gt (by omega),f j (by omega),same j (by omega)]
  · rw [fixed _ (by omega) (by omega),f _ (by omega),same _ (by omega),empty.1]
  · intro j gt
    by_cases moved : j = dst+1
    · subst j
      exact .inl (gone.trans empty.2.symm)
    rw [fixed _ gt moved]
    by_cases off : j < dst+2 ∨ dst+8 ≤ j
    · exact .inl ((f j off).trans (same j moved))
    exact .inr (checked_slot checked (by omega) (by omega))

end Makoto.S1.Chain
