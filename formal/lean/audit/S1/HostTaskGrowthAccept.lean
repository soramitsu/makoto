import HostTaskGrowthEcho

/-! Join the ordinary accept to the descriptor-aware driver. Only a
    nonempty run of the selected main body producing a grant can take
    this branch. Every selected raw transition remains in the proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Mutex.Accept
open Relay.Entry.Socket (decidePath Segment proceed discovered)
variable {q u : Mutex.Start} {xs : List Nat} {m k : Mutex.Machine}

def admission (p : Schema.Program) (q : Mutex.Start) : Option Mutex.Start := do
  guard (q.ctrl.live.fid == 10 && q.ctrl.ticks == 38)
  let f ← p.fns[10]?
  let some (xs,u,.grant _ _) := Relay.Entry.Socket.decidePath p f q | none
  guard (xs ≠ [])
  return u

def connected (p : Schema.Program) (k : Mutex.Machine) : Mutex.Machine :=
  {k with dispatch := fun q => match admission p q with
    | some u => .next u
    | none => k.dispatch q}

theorem single (go : proceed p f q = some u) :
    Passage p root.budget q.ctrl u.ctrl := by
  rw [proceed,runPath,runPathAt] at go
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at go
  obtain ⟨_,_,go⟩ := go
  split at go <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq,
    Bool.and_eq_true,beq_iff_eq] at go
  obtain ⟨_,⟨⟨_,continued⟩,_⟩,_,_,rfl⟩ := go
  exact .one (a := d.advice) (by rw [continued];rfl)

theorem advance (ran : Segment p f q xs u) (steps : xs ≠ []) :
    Passage p root.budget q.ctrl u.ctrl := by
  induction ran with
  | here => contradiction
  | @next v w z rest _ go more ih =>
    by_cases last : rest = []
    · subst rest
      cases more
      exact single go
    exact .join (single go) (ih last)

theorem admitted (ok : admission p q = some u) :
    q.ctrl.live.fid = 10 ∧ q.ctrl.ticks = 38 ∧ Passage p root.budget q.ctrl u.ctrl ∧
    ∃ f xs x z, p.fns[10]? = some f ∧ xs ≠ [] ∧
      decidePath p f q = some (xs,u,.grant x z) ∧ Segment p f q xs u := by
  simp only [admission,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨slot,tick⟩,f,read,pass⟩ := ok
  split at pass <;> try contradiction
  rename_i xs w x z hit
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at pass
  obtain ⟨_,ne,rfl⟩ := pass
  have steps := (discovered hit).1
  exact ⟨slot,tick,advance steps ne,f,xs,x,z,read,ne,hit,steps⟩

theorem attach (p : Schema.Program) (h : Extends m k) :
    Extends (connected p m) (connected p k) := by
  refine ⟨h.arithmetic,?_⟩
  intro q old
  simp only [connected] at old ⊢
  cases a : admission p q with
  | some => rfl
  | none => exact h.keep q (by simpa only [a] using old)


#print axioms single
#print axioms advance
#print axioms admitted
#print axioms attach
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
