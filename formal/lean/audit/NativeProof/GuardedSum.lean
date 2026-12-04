import audit.NativeProof.GuardedSumSource

namespace NativeProof.GuardedSum
open Makoto.Seq

/-- Any source declaration matching the emitted body supplies this equation,
regardless of its own name or the spelling chosen for its parameter. -/
abbrev Equation (f : List Int → Int) := ∀ s, f s = body f s

private theorem prefix_domain (s : List Int) (v : Int) (valid : Domain (push s v)) :
    Domain s := by
  intro i lo hi
  have cell := valid i lo (by rw [len_push]; omega)
  simpa only [get_push_prefix _ _ hi] using cell

private theorem body_push (f : List Int → Int) (s : List Int) (v : Int)
    (valid : Domain (push s v)) : body f (push s v) = f s + v := by
  have nonempty : len (push s v) ≠ 0 := by rw [len_push]; have := len_nonneg s; omega
  rw [body, if_pos valid, if_neg nonempty, len_push, Int.add_sub_cancel, get_push_last]
  have prefix_eq : subrange (push s v) 0 (len s) = s := by
    simpa only [subrange, push, len, Int.toNat_zero, List.drop_zero, Int.toNat_natCast,
      Nat.sub_zero] using (List.take_append_length (l₁ := s) (l₂ := [v]))
  rw [prefix_eq]

theorem valid_total (f : List Int → Int) (eqn : Equation f) (s : List Int) (h : Domain s) :
    f s = s.sum := by
  have rev (t : List Int) : Domain t.reverse → f t.reverse = t.reverse.sum := by
    induction t with
    | nil =>
      intro hw
      rw [eqn, body, if_pos hw]
      rfl
    | cons v t ih =>
      rw [List.reverse_cons]
      intro hw
      change f (push t.reverse v) = (t.reverse ++ [v]).sum
      rw [eqn, body_push _ _ _ hw, ih (prefix_domain _ _ hw), List.sum_append_int]
      simp
  simpa using rev s.reverse (by simpa using h)

noncomputable def canonical (s : List Int) : Int := by
  classical
  exact if Domain s then s.sum else 0

theorem unique_value (f : List Int → Int) (eqn : Equation f) (s : List Int) :
    f s = canonical s := by
  classical
  by_cases ok : Domain s
  · simpa [canonical, ok] using valid_total f eqn s ok
  · rw [eqn, body, if_neg ok, canonical, if_neg ok]

theorem canonical_equation : Equation canonical := by
  classical
  intro s
  by_cases ok : Domain s
  · cases h : s.reverse with
    | nil =>
      have em : s = [] := by simpa using congrArg List.reverse h
      subst s
      rw [canonical, if_pos ok, body, if_pos ok]
      rfl
    | cons v t =>
      have last : s = push t.reverse v := by
        simpa [push] using congrArg List.reverse h
      subst s
      rw [body_push _ _ _ ok, canonical, if_pos ok, canonical, if_pos (prefix_domain _ _ ok)]
      simp [push]
  · rw [canonical, if_neg ok, body, if_neg ok]

theorem update_domain (s : List Int) (i v : Int) (hs : Domain s) (hv : Word v) :
    Domain (update s i v) := by
  intro j lo hi
  rw [len_update] at hi
  rw [get_update]
  split
  · exact hv
  · exact hs _ lo hi

private theorem sum_set (s : List Int) (i : Nat) (v : Int) (hi : i < s.length) :
    (s.set i v).sum = s.sum - s.getD i 0 + v := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have inside : i < s.length := by simpa using hi
      rw [List.set_cons_succ, List.sum_cons, List.sum_cons, List.getD_cons_succ, ih i inside]
      omega

theorem normalized_update (f : List Int → Int) (eqn : Equation f) (s : List Int) (i v : Int)
    (hs : Domain s) (hv : Word v) (lo : 0 ≤ i) (hi : i < len s) :
    f (update s i v) = updateValue f s i v := by
  rw [updateValue, valid_total f eqn _ (update_domain s i v hs hv), valid_total f eqn s hs]
  simp only [update, Makoto.Seq.get, if_pos lo]
  apply sum_set
  unfold len at hi
  omega

end NativeProof.GuardedSum
