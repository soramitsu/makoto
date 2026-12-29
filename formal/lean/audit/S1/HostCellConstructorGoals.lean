import HostCellConstructorFresh

/-! A local verification condition for a constructor followed by
    SharedTryNew. It tests one representative identifier, asks for
    both reply continuations and introduces the intermediate task
    frame itself. Other actions retain the scheduler's own goals. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}


structure Contract (obs : Machine.Obs) where
  frame : Tasks.Tag → Node obs → Prop
  result : Tasks.Tag → Raw.Full.Value → Prop

def scan (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Request) : Option Wrap := do
  let x ← wrapper p b (registered p b q d 1)
  guard (x.src == d.atSite.dst)
  return x

def finish (p : Schema.Program) (b : Raw.Budget) (q : Node obs)
    (d : Request) (x : Wrap) (j : Nat) (yes : Bool) :=
  result p b (registered p b q d j) (renumber x j) (fun _ => yes)

def Returns (s : Contract obs) (p : Schema.Program) (b : Raw.Budget)
    (t : Tasks.Tag) (q : Node obs) (d : Request) (x : Wrap) : Prop :=
  ∀ j, 0 < j → ∀ yes, s.frame t (finish p b q d x j yes)

def Pending (s : Contract obs) (p : Schema.Program) (b : Raw.Budget)
    (t : Tasks.Tag) (u : Node obs) : Prop :=
  ∃ q d x j, 0 < j ∧ make p b q = some d ∧ scan p b q d = some x ∧
    u = registered p b q d j ∧ Returns s p b t q d x

def spec (s : Contract obs) (p : Schema.Program) (b : Raw.Budget) :
    Tasks.Spec (Node obs) Raw.Full.Value where
  frame t q := Separate q ∧ (s.frame t q ∨ Pending s p b t q)
  result := s.result
  cell tag v := ∃ kind, Valid p ⟨kind,tag,v⟩

def Goals (s : Contract obs) (p : Schema.Program) (b : Raw.Budget)
    (o : Heap.Oracle) (rest : Driver obs) (t : Tasks.Tag) (q : Node obs) : Prop :=
  match make p b q with
  | some d => ∃ x, scan p b q d = some x ∧ Returns s p b t q d x
  | none => wrapper p b q = none ∧
    (rest.dispatch q).goals (machine p b o rest) (spec s p b) t

def AllGoals (s : Contract obs) (p : Schema.Program) (b : Raw.Budget) (rest : Driver obs) : Prop :=
  ∀ t q, Separate q → s.frame t q → ∀ o, Goals s p b o rest t q

variable {s : Contract obs} {o : Heap.Oracle} {rest : Driver obs}

theorem scanned (ok : make p b q = some d) (checked : scan p b q d = some x) (pos : 0 < id) :
    wrapper p b (registered p b q d id) = some (renumber x id) ∧
    (renumber x id).cell = ticket d id := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,beq_iff_eq] at checked
  obtain ⟨_,pack,_,src,rfl⟩ := checked
  have w := fresh ok pack src pos
  exact ⟨w,identified (prepared ok) (verified w) src⟩

theorem delivered (apart : Separate q) (pending : Pending s p b t q)
    (o : Heap.Oracle) (rest : Driver obs) :
    ((machine p b o rest).dispatch q).goals (machine p b o rest) (spec s p b) t := by
  obtain ⟨a,d,x,j,pos,made,pack,rfl,returns⟩ := pending
  have ok := (scanned made pack pos).1
  have w := verified ok
  simp only [machine,driver,exclusive w,fallback,ok,Tasks.Action.goals]
  exact ⟨(transferred w apart o).1,.inl (returns j pos (o a.data.next))⟩

#print axioms scanned
#print axioms delivered
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
