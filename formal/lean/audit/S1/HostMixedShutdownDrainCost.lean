import HostMixedShutdownDrainTurn

/-! One worker turn can wake the listener and restore at most four
    credits. Reserve five units for each unspent worker turn. The
    transfer strictly lowers the remaining bound in every case. -/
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

namespace Drain
open Listener.Positive (codes)
variable {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {fd : Int} {cap total i n : Nat}
    {j u : Signal.Joint} {now : Nat} {k : Signal.Choice} {yes : Bool} {w : Mutex.Start}
    {xs : List Nat} {ks : List Turn}

def remaining (worker : Raw.Budget) (j : Signal.Joint) (xs : List Nat) (i : Nat) :=
  5 * ((j.pool.tasks.next - 2) * worker.steps - (xs.length - xs.count 1)) + i + credit j.main

theorem decrease (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (prior : Signal.Paid p worker j.pool xs)
    (hit : Signal.step p worker (clock level minimum slice j)
      (PoolCounter.installed p service level minimum slice worker caller o) j k = some u) :
    let ys := xs ++ [Signal.slot k]
    Signal.Paid p worker u.pool ys ∧ PoolCounter.Valid u.pool ∧
      ∃ a, Watch p f body z fd cap total u a ∧ remaining worker u ys a < remaining worker j xs i := by
  intro ys
  have ev := Signal.taken installed hit
  obtain ⟨paid,growth⟩ := ev.paid (rules code entry) prior
  obtain ⟨n,counter⟩ := valid
  have next := countEvent ev PoolCounter.resuming counter
  refine ⟨paid,⟨_,next⟩,?_⟩
  by_cases main : Signal.slot k = 1
  · obtain ⟨a,watch,unchanged,lower⟩ := primary h src wide ⟨n,counter⟩ hit main
    refine ⟨a,watch,?_⟩
    simp only [remaining,ys,unchanged,List.length_append,List.count_append,main]
    simp
    omega
  obtain ⟨watch,increase⟩ := other h prior.rows.cursor ev main
  refine ⟨i,watch,?_⟩
  have cap := paid.total
  simp [main] at cap growth
  have spent := Nat.mul_le_mul_right worker.steps (Nat.sub_le_sub_right growth 2)
  have low := List.count_le_length (a := 1) (l := xs)
  simp [remaining,ys,main]
  omega

#print axioms decrease
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
