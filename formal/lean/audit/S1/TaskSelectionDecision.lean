import TaskSelectionJudge

/-! A definitive result is exact in either direction. Unsupported
    host or lock relations give no verdict, even if another branch
    would already have failed. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

variable {test : V → Bool} {answer : Bool}

omit [DecidableEq V] in
theorem visited {α : Type} {ys : List α} {visit : α → Option Bool}
    (made : every visit ys = some answer) :
    ∀ y ∈ ys, ∃ v, visit y = some v := by
  induction ys generalizing answer with
  | nil => simp
  | cons x xs ih =>
    simp only [every,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
    obtain ⟨a,h,t,more,_⟩ := made
    exact List.forall_mem_cons.mpr ⟨⟨a,h⟩,ih more⟩

theorem required (ok : Exact m b) (finite : Bounded s)
    (ran : judge m b test n s = some answer)
    (fin : Bound.finishes m (fun v => test v = true) n s) : answer = true := by
  induction n generalizing s answer with
  | zero => cases s <;> simp [judge,Bound.finishes] at ran fin; exact ran.symm.trans fin
  | succ n ih =>
    cases s with
    | exit => exact (Option.some.inj ran).symm.trans fin
    | fault => contradiction
    | running r =>
      simp only [judge,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
      obtain ⟨xs,made,all⟩ := ran
      have steps := fun y => successors (out := y) ok finite made
      cases xs with
      | nil =>
        obtain ⟨y,h⟩ := fin.1
        exact False.elim (List.not_mem_nil ((steps y).mpr h))
      | cons x xs =>
        change every (judge m b test n) (x::xs) = some answer at all
        apply Option.some.inj
        rw [← all,allTrue]
        intro y mem
        have go := (steps y).mp mem
        obtain ⟨v,hy⟩ := visited all y mem
        rw [hy,ih (preserve finite go) hy (fin.2 y go)]

theorem correct (ok : Exact m b)
    (ran : judge m b test n (initial t q) = some answer) :
    answer = true ↔ Bound.finishes m (fun v => test v = true) n (initial t q) :=
  ⟨fun yes => accepted ok (start t q) (yes ▸ ran),required ok (start t q) ran⟩

#print axioms visited
#print axioms required
#print axioms correct
end Makoto.S1.Tasks.Selection.Terminal.Search
