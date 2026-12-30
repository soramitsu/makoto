import HostMixedShutdownWorkerStats
import HostMixedShutdownPassagePublished
import HostWorkerSharedTwoTurns
import HostWorkerJointListening

/-! Worker turns use their own budget throughout a joint replay. Keep
    readiness local to the selected task. A notification is a real
    answer even when ordinary dispatch would report an invalid call. -/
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

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

inductive Duty (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) :
    Mutex.Start → Prop where
  | resume {q w : Mutex.Start} (go : m.dispatch q = .next w)
      (later : Duty p worker m w) : Duty p worker m q
  | add {q : Mutex.Start} {f : EchoCounter.K Mutex.Start}
      (go : m.dispatch q = .atomic 2 3 (EchoCounter.op .service f))
      (later : ∀ x, Raw.Data.inRange .U64 x = true →
        Duty p worker m (f 35 (EchoCounter.word x))) : Duty p worker m q
  | locked {q : Mutex.Start} {n : Nat} {d : Continuous.Lock}
      (hit : Continuous.inspect p worker n q = some d)
      (one : d.request.id = 1)
      (go : m.dispatch q = Continuous.dispatch p worker n q)
      (later : ∀ rx tx x y ticks, EchoLock.statsValue (EchoLock.stats rx tx) = true →
        Continuous.Update p worker d (EchoLock.stats rx tx) (EchoLock.Record.recValue rx tx x y) ticks →
        Duty p worker m (Continuous.back d ticks)) : Duty p worker m q
  | leave {q : Mutex.Start} (done : m.dispatch q = .ret Raw.Full.unit) : Duty p worker m q
  | signal {q : Mutex.Start} (failed : m.dispatch q = .fault .invalid)
      (notice : ∀ j : Signal.Joint, ∀ i, i ≠ 1 → j.main.id = 1 →
        j.pool.tasks.read i = some (.live 14 q) → (Signal.notify p worker m j i).isSome = true) :
      Duty p worker m q

theorem lock {d : Continuous.Lock} (hit : Continuous.inspect p worker n w = some d)
    (one : d.request.id = 1) (go : m.dispatch w = Continuous.dispatch p worker n w)
    (later : ∀ rx tx x y ticks, EchoLock.statsValue (EchoLock.stats rx tx) = true →
      Continuous.Update p worker d (EchoLock.stats rx tx) (EchoLock.Record.recValue rx tx x y) ticks →
      Duty p worker m (Continuous.back d ticks)) : Duty p worker m w :=
  .locked hit one go later

theorem finish (stop : Retirement p worker w y) (law : Duration.ListenerRules p worker m)
    (waiter : y = 0 ∨ y = 1) : Duty p worker m w := by
  rcases waiter with zero | one
  · exact .leave ((stop m law).1 zero).1
  obtain ⟨bad,_,notice⟩ := (stop m law).2 one
  refine .signal bad ?_
  intro s i other id live
  rw [(notice s i other id live).1]
  rfl

theorem ordinaryAnswer (law : Signal.Origins p worker m)
    (other : i ≠ 1) (live : j.pool.tasks.read i = some (.live 14 w))
    (grants : Listener.Segments.grants (m.dispatch w) = [false])
    (ran : Tasks.Fire m j.pool i 14 (m.dispatch w) (.running r)) :
    Signal.Tree.answered p worker d m j i w = true := by
  obtain ⟨yes,choice,hit⟩ := Listener.Segments.granted law ran
  simp only [grants,List.mem_singleton] at choice
  subst yes
  have next : Signal.turn p worker m j i false = some ⟨r,j.main⟩ := by
    simp [Signal.turn,Signal.available,live,other,hit,guard]
  simp [Signal.Tree.answered,grants,next]

theorem Duty.answered (h : Duty p worker m w)
    (origin : Signal.Origins p worker m) (law : PoolCounter.Law m)
    (stats : GoodStats j.pool) (valid : PoolCounter.Valid j.pool) (id : j.main.id = 1)
    (other : i ≠ 1) (live : j.pool.tasks.read i = some (.live 14 w)) :
    Signal.Tree.answered p worker d m j i w = true := by
  cases h with
  | @resume _ target go _ =>
    exact ordinaryAnswer origin other live (by rw [go];rfl) (r := j.pool.resume i 14 target)
      (by rw [go];exact .next)
  | @locked _ n d hit one go _ =>
    obtain ⟨rx,tx,inv⟩ := stats
    obtain ⟨x,y,ticks,_,_,_,_,update⟩ := Continuous.charged (Continuous.reached hit) inv.valid
    have old := inv.cell
    rw [← one] at old
    have fired := Continuous.unique (i := i) (t := 14) (m := m) update hit old
    exact ordinaryAnswer origin other live (by rw [go,Continuous.dispatch,hit];rfl)
      (r := Continuous.publish j.pool i 14 d (EchoLock.Record.recValue rx tx x y) ticks)
      (by rw [go];exact (fired _).mpr rfl)
  | leave done =>
    exact ordinaryAnswer origin other live (by rw [done];rfl) (r := Signal.done j.pool i)
      (by rw [done];exact .finish other)
  | signal _ notice => simp [Signal.Tree.answered,notice j i other id live]
  | @add _ f go _ =>
    obtain ⟨x,cell,_⟩ := valid.cell
    exact ordinaryAnswer origin other live (by rw [go];rfl)
      (r := EchoCounter.after j.pool i 14 2 3 .service f x)
      (by rw [go];exact (EchoCounter.transition law.add cell).mpr rfl)

#print axioms lock
#print axioms finish
#print axioms ordinaryAnswer
#print axioms Duty.answered
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
