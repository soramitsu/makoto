import HostParentShutdown

/-! Track the actual parent across every replayable suffix of
    shutdown. The file descriptor, capacity and accepted count
    are the same at every prefix. A worker selection also decreases
    the shared bound, even while the parent is parked. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

open Mutex.Accept.Continuous
open Shutdown Shutdown.Joint
open Shutdown.Joint.Passage.Frontier.ListenerSteps
variable {j u : Signal.Joint} {z : Shutdown.Spans} {k : Nat}
    {level minimum slice : Nat} {caller : Raw.Budget} {o : Heap.Oracle}
    {service : HostBox.Request emptyObs} {xs : List Nat}

variable {turns : List Turn} {added : Nat}

def Holds (p : Schema.Program) (j : Signal.Joint) (fd : Int) (cap n : Nat) :=
  ∃ v, j.pool.tasks.read 1 = some (.live 10 v) ∧ 38 ≤ v.ctrl.ticks ∧ Account p v fd cap n

theorem seen (watch : Drain.Watch p f body z fd cap n j k) :
    Holds p j fd cap n := by
  obtain ⟨_,v,hit,late,phase⟩ := watch
  exact ⟨v,hit,late,stopping phase⟩

theorem suffix (watch : Drain.Watch p f body z fd cap n j k)
    (src : Shutdown.Layout p f body z) (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (paid : Signal.Paid p worker j.pool xs)
    (hit : Shutdown.Joint.replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j turns = some (u,added)) :
    Holds p u fd cap n ∧ ∃ ys i, Signal.Paid p worker u.pool ys ∧
      PoolCounter.Valid u.pool ∧ Drain.Watch p f body z fd cap n u i ∧
      turns.length + Drain.remaining worker u ys i ≤ Drain.remaining worker j xs k := by
  induction turns generalizing j xs added k with
  | nil =>
    cases hit
    exact ⟨seen watch,xs,k,paid,valid,watch,by simp⟩
  | cons turn tail ih =>
    obtain ⟨now,choice⟩ := turn
    simp only [Shutdown.Joint.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨j',first,_,a,later,rfl,rfl⟩ := hit
    obtain ⟨paid',valid',i,watch',less⟩ :=
      Drain.decrease (level := level) (minimum := minimum) (k := Shutdown.Joint.route j now choice)
        watch src wide valid code entry paid first
    obtain ⟨holds,ys,r,kept,good,last,cost⟩ := ih watch' valid' paid' later
    refine ⟨holds,ys,r,kept,good,last,?_⟩
    rw [List.length_cons]
    omega

theorem all (stop : Drain.Settled p j)
    (wide : 4 ≤ slice) (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (paid : Signal.Paid p worker j.pool xs) :
    ∃ fd cap total bound, Holds p j fd cap total ∧
      ∀ turns u added, Shutdown.Joint.replay p level minimum slice worker
        (PoolCounter.installed p service level minimum slice worker caller o) j turns = some (u,added) →
        Holds p u fd cap total ∧ turns.length ≤ bound := by
  obtain ⟨valid,f,body,z,fd,cap,total,k,src,watch⟩ := stop
  refine ⟨fd,cap,total,Drain.remaining worker j xs k,seen watch,?_⟩
  intro turns u added hit
  obtain ⟨h,_,_,_,_,_,cost⟩ := suffix watch src wide valid code entry paid hit
  exact ⟨h,by omega⟩

#print axioms seen
#print axioms suffix
#print axioms all
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
