import HostCellRelayBudget

/-! Each running state agrees with a successful worker replay from
    the start, possibly with the parent conversion inserted. An invalid
    fallback identifies the first refused worker turn on that replay.
    The fallback says nothing about the unmodeled source behavior. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {r i n : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a u v : Table} {q t : Start}
    {path : Nat → Choices.State} {ids : Nat → Nat}

def Projection (p : Schema.Program) (b : Raw.Budget) (t : Start) (a : Table) (i : Nat) (v : Table) :=
  Continuous.Rounds.trace p b i a = some v ∨
    ∃ j u, i = j+1 ∧ Continuous.Rounds.trace p b j a = some u ∧ v = u.resume 1 10 t

private theorem append (prior : Continuous.Rounds.trace p b i a = some v)
    (go : Continuous.Rounds.next p b v = some u) :
    Continuous.Rounds.trace p b (i+1) a = some u := by
  rw [Continuous.Rounds.append,prior,Option.bind_some,Continuous.Rounds.trace,go]
  rfl

theorem Projection.worker (h : Projection p b t a i v)
    (go : Continuous.Rounds.next p b v = some u) : Projection p b t a (i+1) u := by
  rcases h with trace|⟨j,r,rfl,trace,rfl⟩
  · exact .inl (append trace go)
  rw [next p b r (by decide : 1 ≠ 2)] at go
  obtain ⟨g,move,rfl⟩ := Option.map_eq_some_iff.mp go
  exact .inr ⟨j+1,g,rfl,append trace move,rfl⟩

theorem Projection.parent (h : Projection p b t a i v) (action : Change p b name q t)
    (active : v.tasks.read 1 = some (.live 10 q)) :
    Projection p b t a (i+1) (v.resume 1 10 t) := by
  rcases h with trace|⟨j,r,_,_,rfl⟩
  · exact .inr ⟨i,v,rfl,trace,rfl⟩
  have same : t = q := (Tasks.Thread.live.inj (Option.some.inj active)).2
  subst t
  have conflict := action.move.symm.trans action.cutoff
  contradiction

def Failure (p : Schema.Program) (b : Raw.Budget) (a : Table) (i : Nat) :=
  ∃ j v, (i = j+1 ∨ i = j+2) ∧ Continuous.Rounds.trace p b j a = some v ∧ Refused p b v

theorem Projection.refused (h : Projection p b t a i v) (blocked : Refused p b v) :
    Failure p b a (i+1) := by
  rcases h with trace|⟨j,r,rfl,trace,rfl⟩
  · exact ⟨i,v,.inl rfl,trace,blocked⟩
  obtain ⟨live,none⟩ := blocked
  rw [next p b r (by decide : 1 ≠ 2)] at none
  exact ⟨j,r,.inr rfl,trace,live,Option.map_eq_none_iff.mp none⟩

theorem Stable.prefixes (h : Stable p f k name b q t r a)
    (run : Decision.Run (mixed p b) path ids n) (beg : path 0 = .running a) :
    ∀ i, i ≤ n →
      ((path i = .fault .limit ∨ (path i = .fault .invalid ∧ Failure p b a i)) ∧ i ≤ r) ∨
      ∃ j v, path i = .running v ∧ i+j ≤ r ∧ Stable p f k name b q t j v ∧
        Projection p b t a i v := by
  intro i hi
  induction i with
  | zero => exact .inr ⟨r,a,beg,by omega,h,.inl rfl⟩
  | succ i ih =>
    have step := (run i hi).move
    rcases ih (by omega) with ⟨terminal,_⟩|⟨j,v,eq,time,pending,seen⟩
    · rcases terminal with fault|⟨fault,_⟩ <;> rw [fault] at step <;> cases step
    rw [eq] at step
    have := pending.enabled.1
    rcases pending.advance step with fault|⟨fault,blocked⟩|⟨s,u,now,lt,left,_,progress⟩
    · exact .inl ⟨.inl fault,by omega⟩
    · exact .inl ⟨.inr ⟨fault,seen.refused blocked⟩,by omega⟩
    refine .inr ⟨s,u,now,by omega,left,?_⟩
    rcases progress with ⟨live,rfl⟩|go
    · exact seen.parent pending.action live
    exact seen.worker go

theorem Stable.bound (h : Stable p f k name b q t r a)
    (run : Decision.Run (mixed p b) path ids n) (beg : path 0 = .running a) :
    n ≤ r ∧ (Decision.Stopped (mixed p b) (path n) →
      path n = .fault .limit ∨ (path n = .fault .invalid ∧ Failure p b a n)) ∧
    ∀ i, i ≤ n → ∀ v, path i = .running v →
      Projection p b t a i v ∧ Payloads v ∧ Aligned (Owners.view name) (book name v) v.tasks ∧
      ∀ u, Tasks.Step (mixed p b) (.running v) (.running u) →
        Update (Owners.view name) (book name v) v.tasks (book name u) u.tasks := by
  have all := h.prefixes run beg
  refine ⟨?_,?_,?_⟩
  · rcases all n (Nat.le_refl n) with ⟨_,le⟩|⟨_,_,_,time,_⟩ <;> omega
  · intro stop
    rcases all n (Nat.le_refl n) with ⟨fault,_⟩|⟨_,_,eq,_,stable,_⟩
    · exact fault
    rw [eq] at stop
    obtain ⟨_,step⟩ := stable.enabled.2
    exact (stop _ step).elim
  intro i hi v here
  rcases all i hi with ⟨fault,_⟩|⟨_,_,eq,_,stable,seen⟩
  · rcases fault with fault|⟨fault,_⟩ <;> rw [here] at fault <;> contradiction
  cases here.symm.trans eq
  refine ⟨seen,stable.payloads,stable.owners,?_⟩
  intro u step
  rcases stable.advance step with fault|⟨fault,_⟩|⟨_,_,same,_,_,updated,_⟩
  · contradiction
  · contradiction
  cases same
  exact updated

#print axioms Projection.worker
#print axioms Projection.parent
#print axioms Projection.refused
#print axioms Stable.prefixes
#print axioms Stable.bound
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
