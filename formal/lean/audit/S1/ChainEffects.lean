import ChainRun

/-! Only successful sites have a write footprint. Bytes transferred
through any number of roots stay at their original index. -/
namespace Makoto.S1.Chain

def writes (grants : Grants) (k root j : Nat) : List Call → Nat → Prop
  | [],_ => False
  | g::gs,site => (grants k site = true ∧ j = k ∧ (root = g.a ∨ root = g.c)) ∨
      writes grants k root j gs (site+6)

def Shape.writes (q : Shape) (grants : Grants) (i root j : Nat) : Prop :=
  match q.form with
  | .branch l => i < l ∧ Chain.writes grants i root j q.calls 2
  | .loop .. => ∃ k, k < i ∧ Chain.writes grants k root j q.calls 5
  | .recur .. => ∃ k, k < i ∧ Chain.writes grants k root j q.calls 3

variable {q : Shape} {a b c : Roots} {g : Call} {gs : List Call} {grants : Grants}
  {k i root j site limit : Nat} {x : Int} {grant : Bool} {sizes : Nat → Nat}

theorem Call.changed_off (off : ¬ (grant = true ∧ j = k ∧ (root = g.a ∨ root = g.c))) :
    (g.changed a k x grant root)[j]? = (a root)[j]? := by
  unfold changed
  split
  · rename_i yes
    split
    · rename_i left
      exact List.getElem?_set_ne fun eq => off ⟨yes,eq.symm,.inl left⟩
    · split
      · rename_i right
        exact List.getElem?_set_ne fun eq => off ⟨yes,eq.symm,.inr right⟩
      · rfl
  · rfl

theorem effect_off (off : ¬writes grants k root j gs site) :
    (effect grants k x gs site a root)[j]? = (a root)[j]? := by
  induction gs generalizing site a with
  | nil => rfl
  | cons g gs ih =>
    rw [writes,not_or] at off
    exact (ih off.2).trans (Call.changed_off off.1)

theorem sweep_off (off : ¬∃ k, k < i ∧ writes grants k root j gs site) :
    (sweep gs grants site x i a root)[j]? = (a root)[j]? := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    have before : ¬∃ k, k < i ∧ writes grants k root j gs site := by
      rintro ⟨k,lt,hit⟩
      exact off ⟨k,by omega,hit⟩
    exact (ih before).trans (effect_off fun hit => off ⟨i,Nat.lt_succ_self _,hit⟩)

theorem Shape.output_off (off : ¬q.writes grants i root j) :
    (q.output grants i x a root)[j]? = (a root)[j]? := by
  unfold Shape.output
  unfold Shape.writes at off
  cases form : q.form with
  | branch l =>
    rw [form] at off
    dsimp only
    split
    · rename_i lt
      exact effect_off fun hit => off ⟨lt,hit⟩
    · rfl
  | loop | recur =>
    rw [form] at off
    exact sweep_off off

structure Origin (x : Int) (a b : Roots) : Prop where
  size : ∀ r, (b r).length = (a r).length
  source : ∀ r, r < 3 → ∀ (j : Nat) (v : Value), (b r)[j]? = some v →
    v = .num .u8 x ∨ ∃ u, u < 3 ∧ (a u)[j]? = some v

theorem Origin.refl (x : Int) (a : Roots) : Origin x a a :=
  ⟨fun _ => rfl,fun r lt _ _ hit => .inr ⟨r,lt,hit⟩⟩

theorem Origin.trans (first : Origin x a b) (last : Origin x b c) : Origin x a c := by
  refine ⟨fun r => (last.size r).trans (first.size r),?_⟩
  intro r lt j v hit
  rcases last.source r lt j v hit with byte | ⟨u,inRange,entry⟩
  · exact .inl byte
  · exact first.source u inRange j v entry

theorem Call.changed_origin (src : g.b < 3) (bound : k < (a g.b).length) :
    Origin x a (g.changed a k x grant) := by
  refine ⟨?_,?_⟩
  · intro r
    unfold Call.changed
    split
    · split
      · exact List.length_set
      · split
        · exact List.length_set
        · rfl
    · rfl
  intro r lt j v hit
  by_cases active : grant = true ∧ j = k ∧ (r = g.a ∨ r = g.c)
  · obtain ⟨yes,rfl,which⟩ := active
    by_cases left : r = g.a
    · simp only [Call.changed,yes,left,if_true,List.getElem?_set,Option.getD,
        List.getElem?_eq_getElem bound] at hit
      split at hit
      · cases hit
        exact .inr ⟨_,src,List.getElem?_eq_getElem bound⟩
      · contradiction
    · have right := which.resolve_left left
      unfold Call.changed at hit
      rw [if_pos yes,if_neg left,if_pos right,List.getElem?_set,if_pos rfl] at hit
      split at hit
      · exact .inl (Option.some.inj hit).symm
      · contradiction
  · exact .inr ⟨r,lt,(Call.changed_off active).symm.trans hit⟩

theorem effect_origin (ord : ∀ g ∈ gs, g.Bounded) (fits : ∀ g ∈ gs, g.Fits sizes limit)
    (len : ∀ r, r < 3 → (a r).length = sizes r) (lt : k < limit) :
    Origin x a (effect grants k x gs site a) := by
  induction gs generalizing site a with
  | nil => exact Origin.refl _ _
  | cons g gs ih =>
    have src := (ord g List.mem_cons_self).1.2.1
    have ok := (fits g List.mem_cons_self).2.1
    have now := Call.changed_origin (a := a) (x := x) (grant := grants k site) (k := k)
      src (by rw [len g.b src]; omega)
    refine now.trans (ih (fun _ mem => ord _ (List.mem_cons_of_mem _ mem))
      (fun _ mem => fits _ (List.mem_cons_of_mem _ mem)) ?_)
    intro r lt
    rw [now.size,len r lt]

theorem sweep_origin (ord : ∀ g ∈ gs, g.Bounded) (fits : ∀ g ∈ gs, g.Fits sizes limit)
    (len : ∀ r, r < 3 → (a r).length = sizes r) (le : i ≤ limit) :
    Origin x a (sweep gs grants site x i a) := by
  induction i generalizing a with
  | zero => exact Origin.refl _ _
  | succ i ih =>
    have now := effect_origin (site := site) (grants := grants) (x := x) (k := i)
      ord fits len le
    refine now.trans (ih ?_ (by omega))
    intro r lt
    rw [now.size,len r lt]

theorem Shape.output_origin (bounded : q.Bounded) (safe : q.Safe)
    (len : ∀ r, r < 3 → (a r).length = q.sizes r) (pre : requires i q.form) :
    Origin x a (q.output grants i x a) := by
  obtain ⟨_,_,_,_,_,ord⟩ := bounded
  obtain ⟨_,_,_,fits,limits⟩ := safe
  unfold Shape.output
  unfold Shape.limit at fits
  cases f : q.form <;> rw [f] at pre fits limits
  case branch l =>
    dsimp only
    split
    · exact effect_origin ord fits len (by assumption)
    · exact Origin.refl _ _
  case loop l v d =>
    change i ≤ l at pre
    obtain ⟨le,_⟩ := limits
    exact sweep_origin ord fits len (Nat.le_trans pre le)
  case recur l d => exact sweep_origin ord fits len pre

end Makoto.S1.Chain
