import FrameLoopRows

/-! Prove each obligation in its own scope. In particular, the back
edge receives the counter bound only after that bound has been proved,
and the old-value equality only after the preservation row. -/
namespace Makoto.S1.FrameLoop
open Projection
variable {ρ : Env} {q : Shape}

theorem checks_valid (safe : q.Safe) : Valid q.checks := by
  simp only [Shape.checks,valid_cons,valid_nil,and_true]
  refine ⟨fun _ h => old_read h safe,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro τ h
    obtain ⟨inp,arr⟩ := holds_append.mp h
    exact checked_read (input_iff.mp inp).1 safe.1 ((Forest.arrays_iff.mp arr) q.root q.root_lt).1
  · intro τ h
    obtain ⟨inp,init⟩ := holds_append.mp h
    have lim := (entry_iff.mp (input_iff.mp inp).1).2.2.2.2.2
    have eq : τ.ints 6 = τ.ints 5 := (Cross.asNum_iff.mp init).1
    change τ.ints 6 ≤ ↑q.cap
    have := safe.2.1
    omega
  · exact fun _ h => old_read (from_init (holds_append.mp h).1) safe
  · exact fun _ h => old_read (from_init (holds_append.mp h).1) safe
  · exact fun _ _ => rfl
  · intro τ h
    exact checked_read (from_init (cut_iff.mp h).1) safe.1 (cut_lengths h _ q.root_lt)
  · exact fun _ h => old_read (from_init (cut_iff.mp h).1) safe
  · exact fun _ h => (active (holds_append.mp h).1).2.2.2.1
  · intro τ h
    obtain ⟨body,after⟩ := holds_append.mp (holds_append.mp h).1
    have cut := (active body).1
    exact checked_read (from_init (cut_iff.mp cut).1) safe.1
      (Forest.after_lengths (cut_lengths cut) after _ q.root_lt)
  · intro τ h
    have cut := (active (holds_append.mp (holds_append.mp h).1).1).1
    exact old_read (from_init (cut_iff.mp cut).1) safe
  · exact fun _ h => preserved (holds_append.mp h).1 safe
  · intro τ h
    exact (active (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1).2.2.2.2
  exact fun _ h => Grid.dec_word (head_iff.mp h).2.2

theorem call_valid (bound : q.Bounded) (safe : q.Safe) :
    Valid (cursor.rows 3 3 q.call bodyVars q.body) := by
  apply Forest.rows_valid (ns := q.sizes) bound.1 bound.2.2.2.2.1
  intro τ h
  obtain ⟨cut,_,pos,_⟩ := active h
  obtain ⟨_,i,_,_,hi,_⟩ := entry_iff.mp (from_init (cut_iff.mp cut).1)
  have := i.1
  refine ⟨cut_lengths cut,(τ.ints 3).toNat,by omega,?_⟩
  exact Dispatch.fits_mono (safe.2.2.1 pos).1 (by omega)

theorem exit_valid (safe : q.Safe) : Valid q.exit := by
  rw [Shape.exit,valid_cons]
  refine ⟨?_,valid_nil⟩
  intro τ h
  obtain ⟨cut,inv,_⟩ := head_iff.mp h
  have pre := (input_iff.mp (holds_append.mp (cut_iff.mp cut).1).1).2
  change (q.read (cursor.root q.root)).eval τ 0 < ↑q.post
  change (q.read (cursor.root q.root)).eval τ 0 = (q.read q.root).eval τ 0 at inv
  rw [inv]
  exact Int.lt_of_lt_of_le pre (Int.ofNat_le.mpr safe.2.2.2)

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  simp only [goals,ArrayCall.valid_append]
  exact ⟨⟨⟨Chain.helper_valid,checks_valid safe⟩,call_valid bound safe⟩,exit_valid safe⟩

end Makoto.S1.FrameLoop
