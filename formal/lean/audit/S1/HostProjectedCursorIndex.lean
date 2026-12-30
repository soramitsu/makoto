import HostProjectedCursorPoint

/-! Derive every indexed cut from a completed typed run.
    The driver produces the trace, including every successful effect. -/
namespace Makoto.S1.Raw.Full.Recorded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S V E : Type} {cur : Cursor C} {m : Engine S V E} {p : Program}
    {f : Func} {b : Budget} {n i : Nat} {c z : Config C} {s t : S} {d : Reply S V}
    {out : Answer C S V}

theorem indexed (ok : drive cur m p f b n c s = .success out) :
    0 < out.choices.length ∧ out.choices.length ≤ n ∧
    out.choices.length = out.history.length ∧
    ∀ i, i < out.choices.length → ∃ z t d,
      Cut cur m p f b c s out i z t ∧ Next cur m p f b out i z t d := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effect
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i status no
      have go : Go cur m p f b c s d := ⟨effect,shape,status,no⟩
      cases rest : drive cur m p f b n (step cur p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        obtain ⟨length,bound,same,seen⟩ := ih rest
        refine ⟨by simp,by simpa using bound,by simp [same],?_⟩
        intro i before
        cases i with
        | zero =>
          refine ⟨c,s,d,⟨.here ..,rfl,rfl⟩,rfl,rfl,unspent (.inl status),effect,shape,?_⟩
          exact .inl ⟨Nat.succ_lt_succ length,status,no⟩
        | succ j =>
          obtain ⟨z,t,reply,path,hit⟩ := seen j (Nat.lt_of_succ_lt_succ before)
          exact ⟨z,t,reply,prepend go path,shift hit⟩
    rename_i value status yes
    split at ok <;> try contradiction
    rename_i finish
    cases ok
    refine ⟨Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.zero_le _),rfl,?_⟩
    intro i before
    have one : i = 0 := by simpa using before
    subst i
    exact ⟨c,s,d,⟨.here ..,rfl,rfl⟩,rfl,rfl,unspent (.inr status),effect,shape,
      .inr ⟨rfl,status,yes,rfl,rfl,finish⟩⟩

#print axioms indexed
end Makoto.S1.Raw.Full.Recorded
