import HostWorkerTracker
import HostTaskVariableStable

/-! Carry the same clock account across the variable-depth service.
    Check the newly emitted spawns against Relay.run at the requested
    worker budget, including its socket and both shared handles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage Again
open Dispatch.Rules.Levels.Rounds (Roster Log CellOps)
variable {a : HostBox.Request emptyObs} {minimum slice depth k : Nat}
    {o : Heap.Oracle} {xs : Events} {c : Start} {worker : Raw.Budget}

def configured (p : Schema.Program) (a : HostBox.Request emptyObs) (depth minimum slice : Nat)
    (b : Raw.Budget) (k : Nat) (o : Heap.Oracle) : Mutex.Machine :=
  Constructor.machine p (recap a k).budget o
    (Listener.Configured.service p depth minimum slice b (Clock.renew p a minimum slice b))

theorem configuredChild (ok : Listener.Configured.Dispatches p b worker q v c) :
    Issues p q (.spawn 14 c (Mutex.Accept.back v)) := by
  obtain ⟨src,a,w,read,made,sent⟩ := ok.child
  have sock := (EchoSpawn.checked.mp made).2.1.2.2.1
  have initial : Relay.Entry.Socket.descriptor q = some a.socket := by
    unfold parentSlots at read
    split at read <;> try contradiction
    rename_i x saved
    split at read <;> try contradiction
    cases read
    have eq : some (S1.Value.num .i64 x) = some (S1.Value.num .i64 a.socket) := sock
    simp only [S1.Value.num,Option.some.injEq,S1.Value.scalar.injEq] at eq
    cases eq
    exact Relay.Entry.Socket.loaded saved
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  have base : Raw.beginAt Raw.machine p 14 = some ctrl := opened
  have zero : ctrl.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at base
    obtain ⟨_,_,_,_,rfl⟩ := base
    rfl
  exact ⟨⟨base,zero,rfl,rfl,rfl⟩,rfl,base,zero,rfl,rfl,a.socket,initial,rfl⟩

theorem configuredIssued (q : Start) :
    Issues p q ((configured p a depth minimum slice b k o).dispatch q) := by
  have base : Issues p q ((Clock.renew p a minimum slice b).dispatch q) :=
    ⟨checkedSupply (a := recap a (Clock.allowedUntil minimum slice q)),
      (Clock.renewRules p a minimum slice b).birth q⟩
  simp only [configured,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.Configured.service]
  repeat' first | exact base | exact ⟨trivial,trivial⟩ | split
  exact configuredChild (Listener.Configured.sent (by assumption))

theorem configuredAgreement :
    WorkerAgreement (configured p a depth minimum slice b k o) p a minimum slice b k o := by
  intro w other
  simp only [configured,service,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.Configured.unchanged other,noListener other]

theorem configuredTrack (code : layout p = true) (entry : clearEntry p = true)
    (rows : Roster r) (log : Log (configured p a depth minimum slice b k o) r xs t) :
    Tracked p b r.tasks.next xs t :=
  trackUsing code entry configuredAgreement configuredIssued rows log

theorem configuredCells : CellOps p b (configured p a depth minimum slice b k o) := by
  intro w
  have base := (Clock.renewRules p a minimum slice b).cells w
  simp only [configured,Constructor.machine,Constructor.driver,Constructor.fallback,
    Listener.Configured.service]
  repeat' first | exact base | exact ⟨trivial,trivial⟩ | split

#print axioms configuredCells
#print axioms configuredChild
#print axioms configuredIssued
#print axioms configuredAgreement
#print axioms configuredTrack

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
