import TaskSelectionProgress

/-! Local input conditions suffice to take a continuing step. No evidence
    about the successor itself is required. -/
namespace Makoto.S1.Tasks.Selection
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Q V F : Type}

def Ready (r : Pool Q V) (i : TaskId) (c : Choice V) (a : Action Q V F) :=
  Admitted r c a ∧
  match a with
  | .fault _ => False
  | .ret _ => i ≠ mainId
  | .join j t _ => ∃ v, r.tasks.read j = some (.done t v)
  | .atomic j t _ => ∃ v, r.cells.read j = some ⟨.atomic,t,v⟩
  | .intoInner j k t _ => ∃ v, r.cells.read j = some ⟨k,t,v⟩
  | _ => True

variable [DecidableEq V] {m : Machine Q V F} {r u : Pool Q V}
    {i tag : Nat} {q : Q} {c : Choice V} {xs : List (Input V)}

theorem continues (live : r.tasks.read i = some (.live tag q))
    (ok : Ready r i c (m.dispatch q)) :
    ∃ u, Permitted m r i c ∧ select m r i c = some u ∧ Fire m r i tag (m.dispatch q) (.running u) := by
  have enabled : ∃ u, next m r i tag c (m.dispatch q) = some u := by
    generalize eq : m.dispatch q = a at ok ⊢
    obtain ⟨offer,shape⟩ := ok
    cases a with
    | fault => exact False.elim shape
    | next | spawn | newCell => exact ⟨_,rfl⟩
    | host =>
      obtain ⟨_,answer,_⟩ := offer
      rw [next,answer]
      exact ⟨_,rfl⟩
    | ret =>
      rw [next,if_neg shape]
      exact ⟨_,rfl⟩
    | join =>
      obtain ⟨v,found⟩ := shape
      rw [next,resultAt_iff.mpr found]
      exact ⟨_,rfl⟩
    | intoInner | atomic =>
      obtain ⟨v,found⟩ := shape
      rw [next,readCell_iff.mpr found]
      exact ⟨_,rfl⟩
    | withLock =>
      obtain ⟨_,_,_,_,read,answer,_⟩ := offer
      rw [next,readCell_iff.mpr read,answer]
      exact ⟨_,rfl⟩
  obtain ⟨u,step⟩ := enabled
  refine ⟨_,?_,by simpa only [select,live] using step,fires ok.1 step⟩
  intro t a active
  rw [live] at active
  cases active
  exact ok.1

theorem ready_of_choice (live : r.tasks.read i = some (.live tag q))
    (permit : Permitted m r i c) (move : select m r i c = some u) :
    Ready r i c (m.dispatch q) := by
  have ok := permit tag q live
  have run : next m r i tag c (m.dispatch q) = some u := by simpa [select,live] using move
  have h := fires ok run
  refine ⟨ok,?_⟩
  generalize act : m.dispatch q = a at h ⊢
  cases h with
  | finish worker => exact worker
  | join done | intoInner done | atomic done => exact ⟨_,done⟩
  | _ => trivial

def after (m : Machine Q V F) (r : Pool Q V) (i : TaskId) (c : Choice V) :=
  (select m r i c).getD r

theorem advance (live : r.tasks.read i = some (.live tag q))
    (ok : Ready r i c (m.dispatch q)) :
    Permitted m r i c ∧ select m r i c = some (after m r i c) ∧
    Fire m r i tag (m.dispatch q) (.running (after m r i c)) := by
  obtain ⟨u,permit,step,ran⟩ := continues live ok
  rw [after,step]
  exact ⟨permit,rfl,ran⟩

theorem prepend (permit : Permitted m r i c) (choose : select m r i c = some u)
    (tail : Allowed m u xs) {v : Pool Q V} (finish : replay m u xs = some v) :
    Allowed m r ((i,c)::xs) ∧ replay m r ((i,c)::xs) = some v := by
  refine ⟨⟨permit,?_⟩,by simp [replay,choose,finish]⟩
  intro y result
  rw [choose] at result
  cases result
  exact tail

#print axioms advance
#print axioms ready_of_choice
end Makoto.S1.Tasks.Selection
