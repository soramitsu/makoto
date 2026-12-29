import HostWorkerCoopSearch

/-! A listener extension must check the source park, wake or return.
    A worker extension needs a typed ordinary cause or both parts of
    the actual post and retirement under exactly eight further ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

def WorkerCost (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) (w : Start) (k : Nat) :=
  Refill.Automatic.Cut p b m s.pool i k ∨
    (k = w.ctrl.ticks+8 ∧ ∃ u, notify p (atStep b k) m s i = some u ∧
      Signalled p (atStep b k) m s i u)

def Reason (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) (w : Start) (k : Nat) :=
  (i = 1 ∧ k = b.steps ∧ d.steps < high.steps ∧
    (Pending p high s ∨ zero p high m s = true)) ∨
  (i ≠ 1 ∧ b.steps < k ∧ WorkerCost p b m s i w k)

theorem workerCost (hit : worker p b m s i w = some k) :
    b.steps < k ∧ WorkerCost p b m s i w k := by
  unfold worker at hit
  dsimp only at hit
  split at hit
  · rename_i good
    cases hit
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at good
    obtain ⟨short,t,posted⟩ := good
    exact ⟨short,.inr ⟨rfl,t,posted,signalled posted⟩⟩
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,check,_,lt,rfl⟩ := hit
  exact ⟨lt,.inl (Refill.Automatic.positive check (by omega))⟩

theorem priced (live : s.pool.tasks.read i = some (.live tag w))
    (ok : price p b d high m s i = some fee) :
    (fee = 0 ∧ answered p b d m s i w = true) ∨
    (answered p b d m s i w = false ∧ ∃ k, fee = k+1 ∧ Reason p b d high m s i w k) := by
  simp only [price,live] at ok
  split at ok
  · cases ok
    exact .inl ⟨rfl,by assumption⟩
  rename_i miss
  refine .inr ⟨by simpa using miss,?_⟩
  split at ok
  · rename_i parent
    split at ok <;> try contradiction
    rename_i charged
    cases ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at charged
    exact ⟨_,rfl,.inl ⟨beq_iff_eq.mp parent,rfl,charged.1,listenerCost charged.2⟩⟩
  rename_i other
  obtain ⟨k,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨k,rfl,.inr ⟨by simpa using other,workerCost done⟩⟩

#print axioms workerCost
#print axioms priced
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
