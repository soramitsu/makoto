import HostTaskRoundLockRelease

/-! Slot one of the service receives an actual argument, never a
    synthetic handle. A source read or move cannot change a mutex id. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {worker b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act}
    {id : Nat} {c : Mutex.Start} {bs : List UInt8}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

def MutexSlot (q : Mutex.Start) : Prop :=
  ∀ id, q.aux 1 = some (.shared (.mutex id)) → id = 1

def MutexSource (f : Makoto.S1.Frame) : Prop :=
  ∀ i id, f i = some (.shared (.mutex id)) → id = 1

variable {f g : Makoto.S1.Frame} {args : List Schema.Arg} {ops : List (Bool × Nat)}
    {vs : List Makoto.S1.Value} {x : Makoto.S1.Value}

theorem MutexSource.read {op : Bool × Nat} (h : MutexSource f)
    (ran : Makoto.S1.operand f (Closure.read op) = some (x,g)) :
    (∀ id, x = .shared (.mutex id) → id = 1) ∧ MutexSource g := by
  obtain ⟨move,j⟩ := op
  cases move
  · simp only [Closure.read,Makoto.S1.operand,readSlot,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨_,⟨_,slot,_,_,rfl⟩,rfl,rfl⟩ := ran
    exact ⟨fun id eq => h j id (slot.trans (congrArg some eq)),h⟩
  · simp only [Closure.read,Makoto.S1.operand,readSlot,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨v,⟨_,slot,_,_,rfl⟩,ran⟩ := ran
    split at ran <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ran
    refine ⟨fun id eq => h j id (slot.trans (congrArg some eq)),?_⟩
    intro i id got
    by_cases same : i = j
    · simp [setSlot,same] at got
    exact h i id (by simpa [setSlot,same] using got)

theorem MutexSource.passed (h : MutexSource f)
    (ran : operands f (ops.map Closure.read) = some (vs,g))
    (seen : Makoto.S1.Value.shared (.mutex id) ∈ vs) : id = 1 := by
  induction ops generalizing f vs with
  | nil => cases ran; cases seen
  | cons op ops ih =>
    simp only [List.map_cons,operands,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨v,t,read,tail,_,more,rfl,rfl⟩ := ran
    rcases List.mem_cons.mp seen with here|later
    · exact (h.read read).1 id here.symm
    exact ih (h.read read).2 more later

theorem MutexSource.relay {sent : Makoto.S1.Frame} (h : MutexSource f)
    (ok : Closure.relay f args = some (sent,g)) : MutexSource sent := by
  simp only [Closure.relay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨ops,_,vs,_,ran,rfl,rfl⟩ := ok
  intro i id got
  exact h.passed ran (List.mem_of_getElem? got)

theorem MutexSlot.snapshot (h : MutexSlot q) (ok : Child.snapshot q = some f) : MutexSource f := by
  unfold Child.snapshot at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i a atTwo
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  intro i id got
  match i with
  | 0 | 3 | _+4 => cases got
  | 1 => exact h id got
  | 2 =>
    change q.aux 2 = _ at got
    rw [atTwo] at got
    cases got

theorem MutexSlot.enter (h : MutexSlot q)
    (ok : Child.enter p b q = some w) : MutexSlot w := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,source,_,_,sent,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i mu atOne
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  intro id lookup
  change some (Makoto.S1.Value.shared (.mutex mu)) = _ at lookup
  cases lookup
  exact ((h.snapshot source).relay sent) _ _ atOne

#print axioms MutexSource.read
#print axioms MutexSource.passed
#print axioms MutexSource.relay
#print axioms MutexSlot.snapshot
#print axioms MutexSlot.enter

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
