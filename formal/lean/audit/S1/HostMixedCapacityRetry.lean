import HostMixedCapacityFork

/-! An arbitrary finite sequence of refused accepts leaves just
    the parent active. Every refusal consumes exactly one reply.
    Relate the actual numbered transcript to live scheduler steps. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

inductive Retry (p : Schema.Program) (level minimum slice : Nat)
    (t : Mutex.Table) (a : Mutex.Start) : Nat → Mutex.Table → Mutex.Start → Prop where
  | first : Retry p level minimum slice t a 0 t a
  | more {n : Nat} {s : Mutex.Table} {v w : Mutex.Start} {x : Int} (prior : Retry p level minimum slice t a n s v)
      (hit : attempt p level minimum slice v = some (true,w,x)) :
      Retry p level minimum slice t a (n+1) (s.resume 1 10 w) w

theorem Waiting.step (ready : Waiting p level a) (only : Only t a)
    (hit : attempt p level minimum slice a = some (flag,v,status)) (z : PoolState emptyObs) :
    Tasks.Step (control p level minimum slice worker b o m) (.running t) z ↔
      z = .running (t.resume 1 10 v) := by
  rw [only.schedule,ready.dispatch,hit]
  constructor
  · intro go; cases go; rfl
  rintro rfl
  exact .next

theorem Retry.chain (chain : Retry p level minimum slice t a n s v)
    (ready : Waiting p level a) (only : Only t a) :
    Waiting p level v ∧ Only s v ∧
      Tasks.Reachable (control p level minimum slice worker b o m) (.running t) (.running s) := by
  induction chain with
  | first => exact ⟨ready,only,.refl⟩
  | more prior hit ih =>
    obtain ⟨active,one,path⟩ := ih
    exact ⟨(another active.late hit).1,one.resume _,path.step ((active.step one hit _).mpr rfl)⟩

theorem Retry.charged (chain : Retry p level minimum slice t a n s v) :
    a.ctrl.ticks + n ≤ v.ctrl.ticks ∧ s.cells = t.cells ∧
      v.data.host.world.history.length = a.data.host.world.history.length + n ∧
      ∀ i, v.data.host.tape i = a.data.host.tape (i+n) := by
  induction chain with
  | first => exact ⟨Nat.le_refl _,rfl,rfl,fun _ => rfl⟩
  | more prior hit ih =>
    obtain ⟨elapsed,cells,events,tape⟩ := ih
    have read := received hit
    have used := read.time.1
    refine ⟨by omega,cells,by rw [read.events,events,Nat.add_assoc],?_⟩
    intro i
    rw [← read.tape]
    unfold Machine.tail
    rw [tape,Nat.add_assoc,Nat.add_comm 1]

#print axioms Waiting.step
#print axioms Retry.chain
#print axioms Retry.charged
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
