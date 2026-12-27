import HostFlowContracts

/-! Changing the depth budget can only affect control at the point
    where a new stack frame would exceed the bound. -/
namespace Makoto.S1.HostLive.StaticFlow.Capacity
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {b u : Raw.Budget}
  {c : Raw.Config C} {a : Advice}

theorem sameAct {op : Raw.Op}
    (left : (Raw.act cur b c op).status ≠ .abort .depth)
    (right : (Raw.act cur u c op).status ≠ .abort .depth) :
    Raw.act cur b c op = Raw.act cur u c op := by
  cases op <;> try rfl
  simp only [Raw.act] at left right ⊢
  split at left <;> first | contradiction | skip
  split at right <;> first | contradiction | skip
  simp_all only [↓reduceIte]

theorem sameStep (steps : b.steps = u.steps)
    (left : (Raw.step cur p b a c).status ≠ .abort .depth)
    (right : (Raw.step cur p u a c).status ≠ .abort .depth) :
    Raw.step cur p b a c = Raw.step cur p u a c := by
  simp only [Raw.step] at left right ⊢
  cases t : c.live.stack with
  | nil => rfl
  | cons head rest =>
    rw [t] at left right
    cases head with
    | loop l phase flag =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep,steps]
    | block x =>
      simp only [Raw.dispatch] at left right ⊢
      cases found : cur.fetch x with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [found] at left right
        simp only [Raw.fetch,steps] at left right ⊢
        split <;> try rfl
        split <;> try rfl
        apply sameAct
        · split at left <;> first | contradiction | exact left
        · split at right <;> first | contradiction | exact right

theorem sameSpent (steps : b.steps = u.steps) :
    Full.spent cur b c = Full.spent cur u c := by
  simp only [Full.spent,steps]

#print axioms sameStep
end Makoto.S1.HostLive.StaticFlow.Capacity
