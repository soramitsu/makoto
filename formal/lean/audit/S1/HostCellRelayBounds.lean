import HostCellRelayAdvance

/-! No fairness assumption is needed. A second selection of the
    converted parent can end the schedule early. The upper bound is
    attained by letting the worker finish before that selection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {r n : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a : Table} {q t : Start}
    {path : Nat → Choices.State} {ids : Nat → Nat}

theorem Pending.prefixes (h : Pending p f k name b q t r a)
    (run : Decision.Run (mixed p b) path ids n) (beg : path 0 = .running a) :
    ∀ i, i ≤ n → (path i = .fault .limit ∧ i ≤ r) ∨
      ∃ j v, path i = .running v ∧ i+j = r ∧ Pending p f k name b q t j v := by
  intro i hi
  induction i with
  | zero => exact .inr ⟨r,a,beg,Nat.zero_add _,h⟩
  | succ i ih =>
    have step := (run i hi).move
    rcases ih (by omega) with ⟨terminal,_⟩|⟨j,v,eq,time,pending⟩
    · rw [terminal] at step
      cases step
    rw [eq] at step
    rcases pending.advance step with fault|⟨s,u,now,decr,left,_⟩
    · have := pending.enabled.1
      exact .inl ⟨fault,by omega⟩
    exact .inr ⟨s,u,now,by omega,left⟩

theorem Pending.bound (h : Pending p f k name b q t r a)
    (run : Decision.Run (mixed p b) path ids n) (beg : path 0 = .running a) :
    n ≤ r ∧ (Decision.Stopped (mixed p b) (path n) → path n = .fault .limit) ∧
    ∀ i, i ≤ n → ∀ v, path i = .running v →
      Aligned (Owners.view name) (book name v) v.tasks ∧
      ∀ u, Tasks.Step (mixed p b) (.running v) (.running u) →
        Update (Owners.view name) (book name v) v.tasks (book name u) u.tasks := by
  have all := h.prefixes run beg
  refine ⟨?_,?_,?_⟩
  · rcases all n (Nat.le_refl n) with ⟨_,le⟩|⟨_,_,_,time,_⟩ <;> omega
  · intro stop
    rcases all n (Nat.le_refl n) with ⟨fault,_⟩|⟨_,_,eq,_,pending⟩
    · exact fault
    rw [eq] at stop
    obtain ⟨_,step⟩ := pending.enabled.2
    exact (stop _ step).elim
  intro i hi v here
  rcases all i hi with ⟨fault,_⟩|⟨_,_,eq,_,pending⟩
  · rw [here] at fault; contradiction
  cases here.symm.trans eq
  refine ⟨pending.owners,?_⟩
  intro u step
  rcases pending.advance step with fault|⟨_,_,same,_,_,updated⟩
  · contradiction
  cases same
  exact updated

private theorem choose (h : Pending p f k name b q t r a) :
    ∃ i out, Choices.Chosen (mixed p b) a i out ∧ (out = .fault .limit → r = 1) := by
  obtain ⟨n,u,ran,_,parent⟩ := h.remaining
  rcases parent with ⟨read,_⟩|⟨read,rfl⟩
  · exact ⟨1,_,((move h.parent read).1 _).mpr rfl,by intro eq; contradiction⟩
  cases n with
  | zero => exact ⟨1,_,((cutoff h.parent read).1 _).mpr rfl,fun _ => rfl⟩
  | succ n =>
    rw [Continuous.Rounds.trace] at ran
    rcases h.current with ⟨_,seen,ready⟩|⟨done,_⟩
    · obtain ⟨_,go,_⟩ := Option.bind_eq_some_iff.mp ran
      exact ⟨2,_,(worker ready seen go _).mpr rfl,by intro eq; contradiction⟩
    rw [(Continuous.Rounds.finish done).1] at ran
    contradiction

theorem Pending.attained (h : Pending p f k name b q t r a) :
    ∃ trace tasks, Decision.Run (mixed p b) trace tasks r ∧ trace 0 = .running a ∧
      trace r = .fault .limit := by
  induction r generalizing a with
  | zero => have := h.enabled.1; omega
  | succ r ih =>
    obtain ⟨i,out,chosen,last⟩ := choose h
    have first : Decision.At (mixed p b) (.running a) i out := ⟨a,rfl,chosen⟩
    rcases h.advance first.move with fault|⟨j,u,same,decr,left,_⟩
    · have eq : r = 0 := by have := last fault; omega
      subst r
      refine ⟨fun n => if n = 0 then .running a else out,fun _ => i,?_,rfl,fault⟩
      intro n lt
      obtain rfl : n = 0 := by omega
      exact first
    cases Nat.succ.inj decr
    obtain ⟨trace,tasks,run,beg,done⟩ := ih left
    refine ⟨(fun | 0 => .running a | n+1 => trace n),(fun | 0 => i | n+1 => tasks n),?_,rfl,done⟩
    intro j lt
    cases j with
    | zero =>
      change Decision.At _ (.running a) i (trace 0)
      rw [beg,←same]
      exact first
    | succ j => exact run j (by omega)

#print axioms Pending.prefixes
#print axioms Pending.bound
#print axioms Pending.attained
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
