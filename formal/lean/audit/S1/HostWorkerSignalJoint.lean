import HostWorkerSignalOrdinary

/-! Run a selected task with the cooperative state of the listener.
    An ordinary selection cannot skip over park, spend a wake value
    or silently turn a refused unpark into a successful exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener
variable {base : Mutex.Machine} {i tag minimum slice : Nat} {yes : Bool}
    {a : HostBox.Request emptyObs} {act : Mutex.Act} {budget : Raw.Budget}

structure Joint where
  pool : Table
  main : Positive.Meta

variable {s t : Joint}

def available (s : Joint) (i : Nat) (q : Start) : Bool :=
  if i == 1 then
    decide (s.main.wait = .ready) && s.main.wake.isNone && s.main.result.isNone &&
      place Raw.machine q.ctrl.live.stack != 72
  else true

def turn (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (s : Joint) (i : Nat) (yes : Bool) : Option Joint := do
  let some (.live tag q) := s.pool.tasks.read i | none
  guard (available s i q)
  let r ← select p b base s.pool i tag q yes
  return ⟨r,s.main⟩

theorem ordinary (law : Origins p b base) (ok : turn p b base s i yes = some t) :
    t.main = s.main ∧ ∃ tag q, s.pool.tasks.read i = some (.live tag q) ∧
      (i = 1 → Cooperative.Active s.main ∧ place Raw.machine q.ctrl.live.stack ≠ 72) ∧
      Tasks.Fire base s.pool i tag (base.dispatch q) (.running t.pool) := by
  unfold turn at ok
  split at ok <;> try contradiction
  rename_i tag q live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,allowed,_,hit,rfl⟩ := ok
  refine ⟨rfl,tag,q,live,?_,selected law hit⟩
  rintro rfl
  simp only [available,beq_self_eq_true,if_true,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none,bne_iff_ne] at allowed
  exact ⟨⟨allowed.1.1.1,allowed.1.1.2,allowed.1.2⟩,allowed.2⟩

def notify (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (s : Joint) (i : Nat) : Option Joint := do
  guard (i != 1)
  let some (.live 14 q) := s.pool.tasks.read i | none
  let .fault .invalid := base.dispatch q | none
  let (c,m,next) ← send p b q s.main
  let _ ← retire p b q c m
  return ⟨done s.pool i,next⟩

structure Signalled (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (s : Joint) (i : Nat) (t : Joint) : Prop where
  issued : ∃ q c m z, s.pool.tasks.read i = some (.live 14 q) ∧
    Posted p b q c m ∧ Retired p b q c m z ∧ z.ticks = q.ctrl.ticks+8
  worker : i ≠ 1
  step : Tasks.Step (retiring p b base) (.running s.pool) (.running t.pool)
  after : t.pool = done s.pool i
  target : s.main.id = 1
  wake : t.main = Cooperative.unpark Positive.codes s.main

theorem signalled (ok : notify p b base s i = some t) : Signalled p b base s i t := by
  simp only [notify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,bne_iff_ne] at ok
  obtain ⟨_,worker,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q live
  split at ok <;> try contradiction
  rename_i bad
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨c,m,next,hit,z,last,rfl⟩ := ok
  obtain ⟨post,id,wake⟩ := sent hit
  have doneAt := retired last
  have full : finish p b q = some z := by
    simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,_,_,run,rfl,rfl,_⟩ := hit
    exact Option.bind_eq_some_iff.mpr ⟨(_, _),run,last⟩
  exact ⟨⟨q,c,m,z,live,post,doneAt,(finished full).2.1⟩,worker,
    (completion live worker bad full).2.1,rfl,id,wake⟩


#print axioms ordinary
#print axioms signalled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
