import HostMixedShutdownJointInterruptSafety

/-! Check all finite prefixes starting at the handoff and at every
    additional seed used after a host return. This is a safety proof
    for a driver admitting both answers. No extra wake is included
    in any joint trace, and no raw safety judgment is a premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {K : Signal.Joint → Prop}

structure Checks (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (K : Signal.Joint → Prop) : Prop where
  pass : ∀ j, K j → ∀ n, before p level minimum slice worker m n j = true
  restart : ∀ j, K j → ∀ ks u n, replay p level minimum slice worker m j ks = some (u,n) →
    ∀ v, u.pool.tasks.read 1 = some (.live 10 v) → Again.atPC v = 72 →
    ∀ x, Reply x → ∃ w state, Listener.Positive.awake p (time level minimum slice v) v x =
      some w ∧ Cooperative.Active state ∧ K ⟨u.pool.resume 1 10 w,state⟩

def From (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (K : Signal.Joint → Prop) (j : Signal.Joint) :=
  Cooperative.Active j.main ∧ ∃ r ks n xs, K r ∧ Signal.Paid p worker r.pool xs ∧
    replay p level minimum slice worker m r ks = some (j,n)

theorem seed (ok : K j) (live : Cooperative.Active j.main) (paid : Signal.Paid p worker j.pool xs) :
    From p level minimum slice worker m K j :=
  ⟨live,j,[],0,xs,ok,paid,rfl⟩

theorem extend (old : From p level minimum slice worker m K j) (live : Cooperative.Active u.main)
    (hit : Signal.step p worker (clock level minimum slice j) m j k = some u) :
    From p level minimum slice worker m K u := by
  obtain ⟨_,r,ks,n,xs,base,paid,reached⟩ := old
  have go : step p level minimum slice worker m j 0 k = some u := by
    rw [step,ordinary hit]
    exact hit
  have once : replay p level minimum slice worker m j [(0,k)] =
      some (u,increments m j (route j 0 k)+0) := by
    simp only [replay,go,Option.bind_eq_bind,Option.bind_some]
    rfl
  exact ⟨live,r,_,_,xs,base,paid,replayJoined reached once⟩

theorem From.paid (old : From p level minimum slice worker m K j)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m) :
    ∃ xs, Signal.Paid p worker j.pool xs := by
  obtain ⟨_,_,_,_,_,_,paid,path⟩ := old
  exact ⟨_,((recorded origin path).paid law paid).1⟩

theorem Checks.covered (h : Checks p level minimum slice worker m K) (base : K j) :
    Covered p level minimum slice worker m j := by
  intro ks u n path v live pc x reply
  obtain ⟨w,_,awake,_⟩ := h.restart j base ks u n path v live pc x reply
  exact ⟨w,awake⟩

theorem Checks.closed (h : Checks p level minimum slice worker m K)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m) :
    Closed p level minimum slice worker m (From p level minimum slice worker m K) := by
  refine ⟨fun _ h => h.1,fun _ old => old.paid origin law,?_,?_,?_,?_⟩
  · rintro j ⟨_,r,ks,n,_,base,paid,path⟩
    exact (unbounded origin law paid).mp (h.pass r base) ks j n path
  · intro j old i yes u hit
    apply extend (k := .select i yes) old _ hit
    rw [(Signal.ordinary origin hit).1]
    exact old.1
  · intro j old i u hit
    apply extend (k := .signal i) old _ hit
    obtain ⟨ready,free,result⟩ := old.1
    rw [(Signal.signalled hit).wake]
    simp [Cooperative.unpark,ready,result,Cooperative.Active,free]
  intro j old v live pc x reply
  obtain ⟨_,here⟩ := old.paid origin law
  obtain ⟨_,r,ks,n,_,base,_,path⟩ := old
  obtain ⟨w,state,run,active,fresh⟩ := h.restart r base ks j n path v live pc x reply
  exact ⟨w,state,run,seed fresh active (Signal.primary m here live w)⟩

#print axioms seed
#print axioms extend
#print axioms From.paid
#print axioms Checks.covered
#print axioms Checks.closed
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
