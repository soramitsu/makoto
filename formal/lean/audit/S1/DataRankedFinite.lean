import DataRankedMeaning

/-! A nonempty finite set of answers at every negative index
    suffices for a backward trajectory. No step need be injective
    or surjective. Preserve only answers admitting arbitrarily long
    continuations, then choose successive answers within those sets. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {β : Type}

theorem compact (xs : List β) (P : Nat → β → Prop)
    (mono : ∀ d k y, d ≤ k → P k y → P d y)
    (available : ∀ k, ∃ y ∈ xs, P k y) : ∃ y ∈ xs, ∀ k, P k y := by
  induction xs with
  | nil =>
    obtain ⟨_,bad,_⟩ := available 0
    contradiction
  | cons a rest ih =>
    by_cases all : ∀ k, P k a
    · exact ⟨a,List.mem_cons_self,all⟩
    obtain ⟨d,miss⟩ := Classical.not_forall.mp all
    have later : ∀ k, ∃ y ∈ rest, P k y := by
      intro k
      obtain ⟨y,member,yes⟩ := available (max k d)
      rcases List.mem_cons.mp member with eq | hit
      · subst y
        exact False.elim (miss (mono d _ a (Nat.le_max_right _ _) yes))
      exact ⟨y,hit,mono k _ y (Nat.le_max_left _ _) yes⟩
    obtain ⟨y,hit,yes⟩ := ih later
    exact ⟨y,List.mem_cons_of_mem _ hit,yes⟩

def FiniteRange (f : Nat → β → β) : Prop := ∀ i, ∃ xs : List β, ∀ y, f i y ∈ xs

def reach (f : Nat → β → β) : Nat → Nat → β → Prop
  | 0,_,_ => True
  | k+1,i,y => ∃ z, y = f i z ∧ reach f k (i+1) z

def possible (f : Nat → β → β) (i : Nat) (y : β) : Prop := ∀ k, reach f k i y

variable {f : Nat → β → β}

theorem shorten {d k i : Nat} {y : β} (le : d ≤ k) (ok : reach f k i y) :
    reach f d i y := by
  induction d generalizing k i y with
  | zero => trivial
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨z,eq,more⟩ := ok
      exact ⟨z,eq,ih (by omega : d ≤ k) more⟩

theorem first (finite : FiniteRange f) (a : β) (i : Nat) : ∃ y, possible f i y := by
  obtain ⟨xs,inside⟩ := finite i
  have somePath (k i : Nat) : ∃ y, reach f k i y := by
    induction k generalizing i with
    | zero => exact ⟨a,True.intro⟩
    | succ k ih =>
      obtain ⟨z,yes⟩ := ih (i+1)
      exact ⟨f i z,z,rfl,yes⟩
  have available (k : Nat) : ∃ y ∈ xs, reach f k i y := by
    obtain ⟨z,yes⟩ := somePath k (i+1)
    exact ⟨f i z,inside z,shorten (Nat.le_succ k) ⟨z,rfl,yes⟩⟩
  obtain ⟨y,_,yes⟩ := compact xs (fun k y => reach f k i y)
    (fun _ _ _ le ok => shorten le ok) available
  exact ⟨y,yes⟩

theorem next (finite : FiniteRange f) {i : Nat} {y : β} (ok : possible f i y) :
    ∃ z, y = f i z ∧ possible f (i+1) z := by
  obtain ⟨xs,inside⟩ := finite (i+1)
  let P := fun k z => y = f i z ∧ reach f k (i+1) z
  have available (k : Nat) : ∃ z ∈ xs, P k z := by
    obtain ⟨z,eq,more⟩ := ok (k+2)
    have hit : z ∈ xs := by
      obtain ⟨w,rfl,_⟩ := more
      exact inside w
    exact ⟨z,hit,eq,shorten (Nat.le_succ k) more⟩
  obtain ⟨z,_,yes⟩ := compact xs P
    (fun _ _ _ le good => ⟨good.1,shorten le good.2⟩) available
  exact ⟨z,(yes 0).1,fun k => (yes k).2⟩

noncomputable def backward (finite : FiniteRange f) (a : β) :
    (i : Nat) → {y // possible f i y}
  | 0 => ⟨(first finite a 0).choose,(first finite a 0).choose_spec⟩
  | i+1 =>
    let more := next finite (backward finite a i).property
    ⟨more.choose,more.choose_spec.2⟩

theorem recurrence (finite : FiniteRange f) (a : β) (i : Nat) :
    (backward finite a i).val = f i (backward finite a (i+1)).val :=
  (next finite (backward finite a i).property).choose_spec.1

#print axioms compact
#print axioms shorten
#print axioms first
#print axioms next
#print axioms recurrence
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
