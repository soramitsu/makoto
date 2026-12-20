import MultiRun

/-! A fixed first index can write outside the countdown prefix, even
at a site reached only under a nested guard. Track each array separately
and account only for sites reached on the selected path. -/
namespace Makoto.S1.Multi

def root (second : Bool) (a : Roots) := if second then a.2 else a.1

def Code.writes (second : Bool) (k j : Nat) : Code → Prop
  | .done => False
  | .call rev fixed more =>
      j = (if rev = second then fixed.getD k else k) ∨ more.writes second k j
  | .guard cap yes more =>
      (k < cap ∧ yes.writes second k j) ∨ more.writes second k j

def Shape.writes (q : Shape) (second : Bool) (i j : Nat) : Prop :=
  match q.form with
  | .branch l => i < l ∧ q.code.writes second i j
  | _ => ∃ k, k < i ∧ q.code.writes second k j

variable {q : Shape} {c : Code} {k i j : Nat} {x : Int} {a b d : Roots}
    {second rev : Bool} {fixed : Option Nat}

theorem changed_off (off : j ≠ if rev = second then fixed.getD k else k) :
    (root second (changed rev fixed k x a))[j]? = (root second a)[j]? := by
  cases second <;> cases rev <;> simp [root,changed] at off ⊢ <;>
    exact List.getElem?_set_ne (Ne.symm off)

theorem Code.effect_off (off : ¬c.writes second k j) :
    (root second (c.effect k x a))[j]? = (root second a)[j]? := by
  induction c generalizing a with
  | done => rfl
  | call rev fixed more ih =>
    rw [writes,not_or] at off
    exact (ih off.2).trans (changed_off off.1)
  | guard cap yes more ihYes ihMore =>
    rw [writes,not_or] at off
    rw [effect,ihMore off.2]
    split
    · rename_i active
      exact ihYes fun hit => off.1 ⟨active,hit⟩
    · rfl

theorem Code.sweep_off (off : ¬∃ k, k < i ∧ c.writes second k j) :
    (root second (c.sweep x i a))[j]? = (root second a)[j]? := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    have previous : ¬∃ k, k < i ∧ c.writes second k j := by
      rintro ⟨k,lt,hit⟩
      exact off ⟨k,by omega,hit⟩
    exact (ih previous).trans (effect_off fun hit => off ⟨i,Nat.lt_succ_self _,hit⟩)

theorem Shape.output_off (off : ¬q.writes second i j) :
    (root second (q.output i x a))[j]? = (root second a)[j]? := by
  unfold Shape.output
  unfold Shape.writes at off
  cases form : q.form with
  | branch l =>
    rw [form] at off
    dsimp only
    split
    · rename_i active
      exact Code.effect_off fun hit => off ⟨active,hit⟩
    · rfl
  | loop | recur =>
    rw [form] at off
    exact Code.sweep_off off

/-- Every output cell is either an input cell of one of the arrays or
the ordinary value argument. This property is preserved by composition. -/
structure Origin (x : Int) (a b : Roots) : Prop where
  left : b.1.length = a.1.length
  right : b.2.length = a.2.length
  source : ∀ v ∈ b.1 ++ b.2, v ∈ a.1 ++ a.2 ∨ v = .num .u8 x

theorem Origin.refl (x : Int) (a : Roots) : Origin x a a :=
  ⟨rfl,rfl,fun _ h => Or.inl h⟩

theorem Origin.trans (h : Origin x a b) (g : Origin x b d) : Origin x a d := by
  refine ⟨g.left.trans h.left,g.right.trans h.right,?_⟩
  intro v mem
  exact (g.source v mem).elim (h.source v) Or.inr

theorem changed_origin (kp : k < a.1.length) (kq : k < a.2.length) :
    Origin x a (changed rev fixed k x a) := by
  have left : a.1[k]?.getD .unit ∈ a.1 := by
    rw [List.getElem?_eq_getElem kp]
    exact List.getElem_mem _
  have right : a.2[k]?.getD .unit ∈ a.2 := by
    rw [List.getElem?_eq_getElem kq]
    exact List.getElem_mem _
  cases rev <;> refine ⟨List.length_set,List.length_set,?_⟩ <;>
    intro v mem <;> simp only [changed,Bool.false_eq_true,if_false,if_true,List.mem_append] at mem ⊢
  all_goals
    rcases mem with l | r
    · rcases List.mem_or_eq_of_mem_set l with old | rfl
      · exact Or.inl (Or.inl old)
      · first | exact Or.inr rfl | exact Or.inl (Or.inr right)
    · rcases List.mem_or_eq_of_mem_set r with old | rfl
      · exact Or.inl (Or.inr old)
      · first | exact Or.inr rfl | exact Or.inl (Or.inl left)

theorem Code.effect_origin (kp : k < a.1.length) (kq : k < a.2.length) :
    Origin x a (c.effect k x a) := by
  induction c generalizing a with
  | done => exact Origin.refl _ _
  | call rev fixed more ih =>
    have now := changed_origin (rev := rev) (fixed := fixed) (x := x) kp kq
    exact now.trans (ih (by rw [now.left]; exact kp) (by rw [now.right]; exact kq))
  | guard cap yes more ihYes ihMore =>
    have now : Origin x a (if k < cap then yes.effect k x a else a) := by
      split
      · exact ihYes kp kq
      · exact Origin.refl _ _
    exact now.trans (ihMore (by rw [now.left]; exact kp) (by rw [now.right]; exact kq))

theorem Code.sweep_origin (kp : i ≤ a.1.length) (kq : i ≤ a.2.length) :
    Origin x a (c.sweep x i a) := by
  induction i generalizing a with
  | zero => exact Origin.refl _ _
  | succ i ih =>
    have now := Code.effect_origin (c := c) (x := x) (k := i) (a := a) kp kq
    exact now.trans (ih (by rw [now.left]; omega) (by rw [now.right]; omega))

theorem Shape.output_origin (safe : q.Safe) (left : a.1.length = q.n)
    (right : a.2.length = q.m) (pre : requires i q.form) :
    Origin x a (q.output i x a) := by
  have caps := safe.2.2.2
  unfold Shape.output
  cases form : q.form with
  | branch l =>
    rw [form] at caps
    dsimp only at caps ⊢
    split
    · exact Code.effect_origin (by omega) (by omega)
    · exact Origin.refl _ _
  | loop l v delta | recur l delta =>
    rw [form] at caps pre
    dsimp only at caps ⊢
    change i ≤ l at pre
    exact Code.sweep_origin (by omega) (by omega)

end Makoto.S1.Multi
