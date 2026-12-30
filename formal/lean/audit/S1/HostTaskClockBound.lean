import HostTaskClockParent

/-! A parent successor must fit the supplied clock. A longer option
    replay can only diagnose a failure. It can never supply a successor
    or a returned value to the actual machine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {b worker : Raw.Budget} {a : HostBox.Request emptyObs}
    {u : Mutex.Start} {k : Tasks.Kind} {act : Mutex.Act} {n : Nat}
    {v : Raw.Full.Value}

theorem nextBound (ok : (bound b q n act).action = .next u) :
    spent Raw.machine b q.ctrl = false ∧ n ≤ b.steps ∧ act = .next u := by
  unfold bound at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  exact ⟨Bool.eq_false_iff.mpr (by assumption),by omega,ok⟩

theorem diagnostic (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) (k : Tasks.Kind) :
    ∃ why, (diagnose p b q k).action = .fault why := by
  simp only [diagnose]
  split
  · split
    · unfold bound
      split
      · exact ⟨_,rfl⟩
      exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem optionNext (ok : (option p b q k).action = .next u) :
    unwrap p b q k = some (u,none) ∧ spent Raw.machine b q.ctrl = false ∧ u.ctrl.ticks ≤ b.steps := by
  unfold option at ok
  split at ok
  · rename_i z found
    obtain ⟨running,fits,step⟩ := nextBound ok
    obtain ⟨z,val⟩ := z
    cases val <;> cases step
    exact ⟨found,running,fits⟩
  obtain ⟨_,fault⟩ := diagnostic p b q k
  rw [fault] at ok
  contradiction

theorem optionReturn (ok : (option p b q k).action = .ret v) :
    ∃ z, unwrap p b q k = some (z,some v) ∧ spent Raw.machine b q.ctrl = false ∧
      z.ctrl.ticks ≤ b.steps := by
  unfold option at ok
  split at ok
  · rename_i z found
    unfold bound at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    obtain ⟨z,val⟩ := z
    cases val <;> cases ok
    exact ⟨z,found,Bool.eq_false_iff.mpr (by assumption),Nat.le_of_not_gt (by assumption)⟩
  obtain ⟨_,fault⟩ := diagnostic p b q k
  rw [fault] at ok
  contradiction

theorem ordinaryNext (ok : (ordinary b q act).action = .next u) :
    spent Raw.machine b q.ctrl = false ∧ u.ctrl.ticks ≤ b.steps := by
  cases act with
  | next z =>
    simp only [ordinary] at ok
    obtain ⟨running,fits,eq⟩ := nextBound ok
    cases eq
    exact ⟨running,fits⟩
  | fault => cases ok
  | spawn =>
    simp only [ordinary] at ok
    obtain ⟨_,_,eq⟩ := nextBound ok
    contradiction
  | _ =>
    simp only [ordinary] at ok
    split at ok <;> cases ok

theorem guarded (here : q.ctrl.live.fid = 10) (ok : (classify p b q act).action = .next u) :
    spent Raw.machine b q.ctrl = false ∧ u.ctrl.ticks ≤ b.steps := by
  simp only [classify,here,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
  split at ok
  · cases ok
  split at ok
  · exact (optionNext ok).2
  split at ok
  · exact (optionNext ok).2
  exact ordinaryNext ok

theorem checkedNext (here : q.ctrl.live.fid = 10)
    (ok : (checkedTail p a worker).dispatch q = .next u) :
    spent Raw.machine a.budget q.ctrl = false ∧ u.ctrl.ticks ≤ a.budget.steps := guarded here ok

theorem wrapped {x : Wrap} {o : Heap.Oracle} (ok : wrapper p b q = some x) :
    spent Raw.machine b q.ctrl = false ∧ (result p b q x o).ctrl.ticks ≤ b.steps := by
  obtain ⟨_,_,_,_,called,_⟩ := (verified ok).call
  obtain ⟨w,tail,loc,z,top,hit⟩ := called.reads
  refine ⟨?_,?_⟩
  · simp [spent,top,hit,Nat.not_le.mpr called.room]
  change (Constructor.next p b q).ticks ≤ b.steps
  rw [called.tick]
  exact called.room

theorem selectedNext (here : q.ctrl.live.fid = 10)
    (ok : (checkedMachine p a worker).dispatch q = .next u) :
    spent Raw.machine a.budget q.ctrl = false ∧ u.ctrl.ticks ≤ a.budget.steps := by
  simp only [checkedMachine,machine,driver,fallback] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i x found
    cases ok
    exact wrapped found
  exact checkedNext here ok

#print axioms nextBound
#print axioms diagnostic
#print axioms optionNext
#print axioms optionReturn
#print axioms ordinaryNext
#print axioms guarded
#print axioms checkedNext
#print axioms wrapped
#print axioms selectedNext
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
