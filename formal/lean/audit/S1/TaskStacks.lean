import TaskDiscipline
import Stacks

/-! Connect to program verification conditions and the procedure stack. -/

namespace Makoto.S1.Stacks

open Tasks Tasks.Rights

variable {S V : Type} {p : Program S V} {d : Driver S V} {target : V → Prop}
  {R : RightsOf (Stack S V)} {X : Stack S V → Prop} {id : Nat} {s : S}

/-- The nonempty host reply condition follows from compatibility of the
    existing primitive adapter. No new scheduling premise is needed. -/
theorem responsive (adapter : Compatible p d) :
    Responsive (machine p d) (spec p d target) := by
  intro tag q frameOK
  change Replies (dispatch p d q)
  cases q with
  | pop t x k =>
    cases k with
    | loop =>
      rw [dispatch]
      split <;> trivial
    | _ => cases x <;> trivial
  | go t c k =>
    obtain ⟨_,_,w,_⟩ := frameOK
    cases c with
    | act op =>
      have issue := adapter.issue op t w.1
      rw [dispatch]
      cases act : d.issue op t with
      | host =>
        rw [act] at issue
        exact issue.1
      | _ => trivial
    | _ => trivial

/-- Arbitrary procedures, continuations, child tasks and oracle outcomes.
    Forward goals establish the result predicates. A separate local
    discipline checks the stack positions where a right is transferred. -/
theorem scheduled_progress [DecidableEq V]
    (goals : Forward.AllGoals p) (adapter : Compatible p d) (pre : (p.lookup id).pre s)
    (rules : Discipline R (machine p d) X)
    (control : X (start p id s)) (empty : Rights.Empty R (start p id s))
    {out : State (Stack S V) V Fault}
    (reach : Reachable (machine p d) (initial 0 (start p id s)) out) :
    Complete R (machine p d) (spec p d (inputResult p id s)) 0 out :=
  rules.complete (root := 0) (entry := start p id s)
    (scheduler_goals (inputResult p id s) goals adapter) (responsive adapter)
    (start_ready (target := inputResult p id s) ((Forward.exact p).mp goals) pre (fun t _ post => ⟨t,post⟩))
    control empty reach

end Makoto.S1.Stacks
