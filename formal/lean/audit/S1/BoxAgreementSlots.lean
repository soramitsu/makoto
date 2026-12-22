import OpenBoxes

/-! Occupied owners agree with the corresponding word. The mask
contains all possible owner destinations, including the formal slots.
No constraint is placed on an empty slot's historical bits. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def Agree (mask : Live) (s : State) (l : Frame) :=
  ∀ i v, l i = some v → i ∈ mask ∧ ∃ x, v = boxed x ∧ s i = some x

def passive : Action → Bool
  | .drop _ | .send _ none => true
  | _ => false

variable {mask is : Live} {s : State} {l m r : Frame} {i j : Nat} {v : Int} {a : Action}

theorem initial_ok (xs : Live) (sub : xs ⊆ mask) (s : State) :
    Agree mask s (project xs s) := by
  intro i v hit
  unfold project at hit
  split at hit
  · obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨sub (by assumption),x,rfl,e⟩
  · contradiction

theorem Agree.clearAt (ok : Agree mask s l) (i : Nat) : Agree mask s (setSlot l i none) := by
  intro j w hit
  by_cases eq : j = i
  · simp [setSlot,eq] at hit
  exact ok j w (by simpa [setSlot,eq] using hit)

theorem Agree.write (ok : Agree mask s l) (outside : i ∉ mask) (x : Int) :
    Agree mask (Bridge.set s i x) l := by
  intro j w hit
  obtain ⟨member,y,rfl,e⟩ := ok j w hit
  have neq : j ≠ i := by rintro rfl; contradiction
  exact ⟨member,y,rfl,by simpa [Bridge.set,neq]⟩

theorem Agree.update (ok : Agree mask s l) (inside : i ∈ mask) (x : Int) :
    Agree mask (Bridge.set s i x) (setSlot l i (some (boxed x))) := by
  intro j w hit
  by_cases eq : j = i
  · subst j
    simp only [setSlot,↓reduceIte,Option.some.injEq] at hit
    exact ⟨inside,x,hit.symm,by simp [Bridge.set]⟩
  obtain ⟨member,y,rfl,e⟩ := ok j w (by simpa [setSlot,eq] using hit)
  exact ⟨member,y,rfl,by simpa [Bridge.set,eq]⟩

theorem moved {w : Value} (ok : Agree mask s l)
    (done : operand l (.move i) = some (w,r)) :
    w = boxed (Bridge.read s (.reg i)) ∧ Agree mask s r := by
  cases h : l i with
  | none => simp [operand,readSlot,h] at done
  | some a =>
    obtain ⟨_,x,rfl,value⟩ := ok i a h
    cases Option.some.inj ((remove_live h).1.symm.trans done)
    exact ⟨by simp [Bridge.read,value],ok.clearAt i⟩

theorem taken {vs : List Value} (ok : Agree mask s l)
    (done : operands l (is.map Operand.move) = some (vs,r)) :
    vs = is.map (fun i => boxed (Bridge.read s (.reg i))) ∧ Agree mask s r := by
  induction is generalizing l vs with
  | nil => cases done; exact ⟨rfl,ok⟩
  | cons i rest ih =>
    simp only [List.map_cons,operands,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at done
    obtain ⟨⟨w,t⟩,first,⟨ws,u⟩,next,eq⟩ := done
    cases eq
    obtain ⟨rfl,after⟩ := moved ok first
    obtain ⟨rfl,final⟩ := ih after next
    exact ⟨rfl,final⟩

theorem inert (ok : Agree mask s l) (good : passive a = true)
    (done : applyAction l v a = some r) : Agree mask s r := by
  cases a with
  | drop i =>
    cases atI : l i with
    | none => simp [applyAction,dropPlace,readView,view,atI] at done
    | some w =>
      obtain ⟨_,_,rfl,_⟩ := ok i w atI
      cases Option.some.inj ((remove_live atI).2.1.symm.trans done)
      exact ok.clearAt i
  | move => contradiction
  | send is dst =>
    cases dst with
    | some => contradiction
    | none =>
      obtain ⟨⟨_,t⟩,sent,eq⟩ := Option.bind_eq_some_iff.mp done
      cases eq
      exact (taken ok sent).2

theorem relocated (ok : Agree mask s l) (whereTo : j ∈ mask)
    (done : applyAction l v (.move i j) = some r) :
    Agree mask (Bridge.set s j (Bridge.read s (.reg i))) r := by
  obtain ⟨⟨w,t⟩,first,placed⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨rfl,agree⟩ := moved ok first
  change install t (some j) _ = some r at placed
  rw [install] at placed
  split at placed
  · cases placed; exact agree.update whereTo _
  · contradiction

#print axioms initial_ok
#print axioms moved
#print axioms taken
#print axioms inert
#print axioms relocated
end Makoto.S1.Linear.Agreement
