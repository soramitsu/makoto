import HostMixedShutdownPassageTurn

/-! Use existing worker accounts at any reached listener header.
    New listener turns can add at most one worker each. Apply the
    drain estimate after the last permitted pre-shutdown turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

def depth (worker : Raw.Budget) (j : Signal.Joint) (xs : List Nat) (n : Nat) :=
  n + 5 * ((j.pool.tasks.next - 2 + n) * worker.steps - (xs.length - xs.count 1)) + 11

theorem spent {added : Nat} (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker j.pool xs)
    (run : Run p level minimum slice worker m j ks u added)
    (limit : (ks.map slot).count 1 ≤ n) :
    (u.pool.tasks.next - 2) * worker.steps ≤ (j.pool.tasks.next - 2 + n) * worker.steps ∧
      xs.length - xs.count 1 + (ks.length - (ks.map slot).count 1) ≤
        (j.pool.tasks.next - 2 + n) * worker.steps := by
  obtain ⟨paid,growth⟩ := run.paid law prior
  have le := Nat.mul_le_mul_right worker.steps
    (show u.pool.tasks.next - 2 ≤ j.pool.tasks.next - 2 + n by omega)
  have cap := paid.total
  simp only [List.length_append,List.length_map,List.count_append] at cap
  have x := List.count_le_length (a := 1) (l := xs)
  have k := List.count_le_length (a := 1) (l := ks.map slot)
  rw [List.length_map] at k
  exact ⟨le,by omega⟩

theorem ByTurn.height (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (prior : Signal.Paid p worker j.pool xs)
    (turn : ByTurn p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j n) :
    Height p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j
      (depth worker j xs n) := by
  let m := PoolCounter.installed p service level minimum slice worker caller o
  have law : Duration.ListenerRules p worker m := rules code entry
  intro ks u added hit
  by_cases enough : n ≤ (ks.map slot).count 1
  · obtain ⟨front,back,t,a,b,rfl,count,again,last,rfl⟩ := Drain.splitAtTurn hit enough
    obtain ⟨valid,f,body,z,fd,cap,total,i,src,watch⟩ := turn front t a again (Nat.le_of_eq count.symm)
    have run := recorded installed again
    have paid := (run.paid law prior).1
    have stop : Height p level minimum slice worker m t
        (Drain.remaining worker t (xs ++ front.map slot) i + 1) :=
      Drain.height watch src wide valid code entry paid
    have small := Drain.brief watch
    have length := stop back _ _ last
    simp only [Drain.remaining,List.length_append,List.count_append,List.length_map,count] at length
    obtain ⟨room,upper⟩ := spent law prior run (Nat.le_of_eq count)
    rw [count] at upper
    have x := List.count_le_length (a := 1) (l := xs)
    have k := List.count_le_length (a := 1) (l := front.map slot)
    rw [List.length_map,count] at k
    rw [List.length_append,depth]
    omega
  have cap := (spent law prior (recorded installed hit) (Nat.le_of_not_ge enough)).2
  unfold depth
  omega

#print axioms spent
#print axioms ByTurn.height
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
