import HostScheduleResultTransfers

/-! Separate the first selection from all earlier prefixes of a live run. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V] {v : V} {i : Nat}

def FirstDelivery (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (x : System C V) (i : Nat) (v : V) (rest : List (Answer V)) :=
  ∃ before a after, rest = before ++ a :: after ∧
    Delivered (tick cur p b c (run cur p b c x before) a).pool i v ∧
    ∀ pre tail, before = pre ++ tail →
      (run cur p b c x pre).pool.current.id ≠ i ∧ Buffered (run cur p b c x pre).pool i v

theorem firstDelivery {rest : List (Answer V)}
    (saved : UntilSelection cur p b c x i v rest) :
    FirstDelivery cur p b c x i v rest ∨
      ∀ pre tail, rest = pre ++ tail → Buffered (run cur p b c x pre).pool i v := by
  induction rest generalizing x with
  | nil =>
    right
    intro pre tail eq
    have h := List.append_eq_nil_iff.mp eq.symm
    rw [h.1]
    exact saved
  | cons a xs ih =>
    obtain ⟨pending,other,delivered | kept⟩ := saved
    · refine .inl ⟨[],a,xs,rfl,delivered,?_⟩
      intro pre tail eq
      rw [(List.append_eq_nil_iff.mp eq.symm).1]
      exact ⟨Ne.symm other,pending⟩
    rcases ih kept with ⟨before,f,after,cut,got,waiting⟩ | all
    · refine .inl ⟨a::before,f,after,by rw [cut];rfl,got,?_⟩
      intro pre tail eq
      cases pre with
      | nil => exact ⟨Ne.symm other,pending⟩
      | cons h pre =>
        obtain ⟨rfl,split⟩ := List.cons.inj eq
        exact waiting pre tail split
    right
    intro pre tail eq
    cases pre with
    | nil => exact pending
    | cons h pre =>
      obtain ⟨rfl,split⟩ := List.cons.inj eq
      exact all pre tail split

#print axioms firstDelivery
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
