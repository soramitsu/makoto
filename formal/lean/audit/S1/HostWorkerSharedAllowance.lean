import EchoStartControl

/-! Compare successful raw control traces with different clocks and
    depths. Each successful trace keeps its own bounds and arrives at
    the same configuration for the given advice. -/
namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d : Raw.Budget} {a : Raw.Advice}
    {c z u : Raw.Config Window} {xs : List Raw.Advice} {k : Raw.Op}

def within (b : Raw.Budget) (c : Raw.Config Window) : Prop :=
  c.ticks ≤ b.steps ∧ c.saved.length < b.depth

private theorem compareAction (ok : within b c)
    (go : (act machine b c k).status = .running)
    (also : (act machine d c k).status = .running) :
    within b (act machine b c k).state ∧ act machine b c k = act machine d c k := by
  obtain ⟨steps,deep⟩ := ok
  cases k <;> try exact ⟨⟨steps,deep⟩,rfl⟩
  case jump i leave =>
    simp only [act]
    split <;> exact ⟨⟨steps,deep⟩,trivial⟩
  case call =>
    simp only [act] at go also ⊢
    split at go <;> try contradiction
    rename_i room
    split at also <;> try contradiction
    rename_i other
    rw [if_neg room,if_neg other]
    exact ⟨⟨steps,by simp only [List.length_cons]; omega⟩,rfl⟩
  case ret =>
    rw [act,act]
    cases eq : c.saved with
    | nil => exact ⟨⟨steps,deep⟩,rfl⟩
    | cons _ more =>
      simp only [eq,List.length_cons] at deep
      exact ⟨⟨steps,by change more.length < b.depth; omega⟩,rfl⟩

private theorem compareStep (ok : within b c)
    (go : (step machine p b a c).status = .running)
    (also : (step machine p d a c).status = .running) :
    within b (step machine p b a c).state ∧ step machine p b a c = step machine p d a c := by
  simp only [step] at go also ⊢
  cases top : c.live.stack with
  | nil => exact ⟨ok,rfl⟩
  | cons h rest =>
    rw [top] at go also
    cases h with
    | block x =>
      simp only [dispatch] at go also ⊢
      cases fetch : machine.fetch x with
      | none => exact ⟨ok,rfl⟩
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [fetch] at go also
        simp only [Raw.fetch] at go also ⊢
        split at go <;> try contradiction
        rename_i free
        rw [if_neg free] at also ⊢
        rw [if_neg free]
        split at go <;> try contradiction
        rename_i paid
        split at also <;> try contradiction
        rename_i paid'
        rw [if_neg paid,if_neg paid']
        exact compareAction ⟨Nat.le_of_not_gt paid,ok.2⟩ go also
    | loop l phase _ =>
      cases phase with
      | top =>
        simp only [dispatch,phaseStep] at go also ⊢
        split at go <;> try contradiction
        rename_i paid
        split at also <;> try contradiction
        rename_i paid'
        rw [if_neg paid,if_neg paid']
        exact ⟨⟨Nat.le_of_not_gt paid,ok.2⟩,rfl⟩
      | head =>
        simp only [dispatch,phaseStep]
        (repeat' split) <;> exact ⟨ok,trivial⟩
      | body => exact ⟨ok,rfl⟩

theorem compareRuns (ok : within b c) (go : run p b xs c = some z)
    (also : run p d xs c = some u) : within b z ∧ z = u := by
  induction xs generalizing c with
  | nil =>
    cases Option.some.inj go
    exact ⟨ok,Option.some.inj also⟩
  | cons a xs ih =>
    rw [run] at go also
    split at go <;> try contradiction
    rename_i live
    split at also <;> try contradiction
    rename_i other
    obtain ⟨bounded,equal⟩ := compareStep ok live other
    rw [← equal] at also
    exact ih bounded go also

#print axioms compareRuns
end Makoto.S1.Raw.Full.Goal.EchoStart
