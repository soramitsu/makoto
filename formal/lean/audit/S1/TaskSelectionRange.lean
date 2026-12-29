import TaskSelectionBound

/-! Each live task has a finite index, even after spawns and joins.
    This property needs no precondition about handles or progress. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}

def Bounded : State Q V F → Prop
  | .running r => r.tasks.Valid (fun _ _ => True)
  | _ => True

omit [DecidableEq V] in
theorem start (tag : Tag) (q : Q) : Bounded (initial tag q : State Q V F) :=
  (Table.valid_empty _).push trivial

theorem preserve (before : Bounded s) (go : Step m s out) : Bounded out := by
  cases go with
  | @schedule pool j tag frame _ active act =>
    generalize m.dispatch frame = action at act
    rw [Bounded] at before
    cases act <;> simp only [Bounded,Pool.resume,Pool.replaceCell]
    all_goals first
      | trivial
      | exact before.replace active trivial
      | exact (before.replace active trivial).push trivial
      | exact (before.replace active trivial).erase _

theorem bounded (ok : Reachable m (initial t q) out) : Bounded out := by
  induction ok with
  | refl => exact start _ _
  | step _ go ih => exact preserve ih go

#print axioms start
#print axioms preserve
#print axioms bounded

end Makoto.S1.Tasks.Selection.Terminal.Search
