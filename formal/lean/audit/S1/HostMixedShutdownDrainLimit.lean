import HostMixedShutdownDrainReached

/-! Reduce the remaining termination obligation to a bound on
    listener selections before the verified final loop. At any of
    its four phases the outstanding worker accounts suffice. -/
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

def Settled (p : Schema.Program) (j : Signal.Joint) : Prop :=
  PoolCounter.Valid j.pool ∧
    ∃ f body z fd cap total i, Layout p f body z ∧ Watch p f body z fd cap total j i

def Limit (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) : Prop :=
  ∃ n, ∀ ks j added, replay p level minimum slice worker m (Signal.fresh v) ks = some (j,added) →
    ¬ Settled p j → (ks.map slot).count 1 < n

theorem Settled.kept (h : Settled p j) (wide : 4 ≤ slice)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (prior : Signal.Paid p worker j.pool xs)
    (hit : step p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j now k = some u) :
    Settled p u := by
  obtain ⟨valid,f,body,z,fd,cap,total,i,src,watch⟩ := h
  obtain ⟨_,next,a,kept,_⟩ := decrease watch src wide valid code entry prior hit
  exact ⟨next,f,body,z,fd,cap,total,a,src,kept⟩

theorem listenerBound (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Limit p level minimum slice worker m v ↔
      ¬ Infinite p level minimum slice worker m (Signal.fresh v) := by
  intro m
  have law : Duration.ListenerRules p worker m := rules code entry
  have initial : Signal.Paid p worker (Signal.fresh v).pool [] := Signal.initial p worker v
  constructor
  · rintro ⟨n,bound⟩ ⟨states,start,path⟩
    obtain ⟨ks,added,hit,run,_,long⟩ := recurring installed law start path n
    have done := Classical.byContradiction fun bad =>
      (Nat.not_lt.mpr long) (bound ks _ added hit bad)
    obtain ⟨valid,f,body,z,fd,cap,total,i,src,watch⟩ := done
    have paid := (run.paid law initial).1
    have stop := height (service := service) (caller := caller) (o := o)
      (level := level) (minimum := minimum) watch src wide valid code entry paid
    let offset := n * (worker.steps+1)
    exact stop.stops ⟨fun i => states (offset+i),rfl,fun i => path (offset+i)⟩
  intro stops
  obtain ⟨n,bound⟩ := (heightBound installed law initial).mpr stops
  refine ⟨n,fun ks u count hit _ => ?_⟩
  have le := List.count_le_length (a := 1) (l := ks.map slot)
  rw [List.length_map] at le
  exact Nat.lt_of_le_of_lt le (bound _ _ _ hit)

theorem criterion (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    (∃ n, complete p level minimum slice worker m n (Signal.fresh v) = true) ↔
      AllReady p level minimum slice worker m (Signal.fresh v) ∧
      Limit p level minimum slice worker m v := by
  intro m
  have iff := listenerBound (service := service) (level := level) (minimum := minimum)
    (worker := worker) (caller := caller) (o := o) (v := v) code entry wide
  exact (installedDepth code entry).trans (and_congr_right fun _ => iff.symm)

#print axioms Settled.kept
#print axioms listenerBound
#print axioms criterion
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
