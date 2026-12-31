import HostTypedExitSettle
import HostMixedShutdownChoice

/-! The close path may keep the record of a declined launch. Only
    resident cell references enter the last-owner test. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
namespace ExitFrames

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func}
    {q : Node obs} {r : Pool obs} {s t : S1.Frame} {j : Nat}

def ClearOf (s : S1.Frame) (j : Nat) : Prop :=
  ∀ k, k < 48 → j ∉ Mutex.Lifetime.refs id (s k)

/-- Auxiliary cells at the exit of either polling branch. -/
def Closing (s : S1.Frame) : Prop :=
  s = Mutex.Accept.fixed ∨ s = setSlot Mutex.Accept.fixed 38 (some (.record 3 []))

theorem clearAfter (rights : Closing s)
    (drop : Listener.Positive.dropBoth f s = some t) : ClearOf t j := by
  obtain ⟨_,_,_,_,atom,mutex,keep⟩ := Listener.Positive.released drop
  intro i _
  by_cases a : i = 17
  · subst i; simp [atom,Mutex.Lifetime.refs]
  by_cases m : i = 12
  · subst i; simp [mutex,Mutex.Lifetime.refs]
  rw [keep i a m]
  rcases rights with rfl|rfl
  · simp [Mutex.Accept.fixed,EchoShared.install,setSlot,a,m,Mutex.prior,Mutex.Lifetime.refs]
  by_cases mark : i = 38
  · subst i; simp [setSlot,Mutex.Lifetime.refs]
  simp [Mutex.Accept.fixed,EchoShared.install,setSlot,a,m,mark,Mutex.prior,Mutex.Lifetime.refs]

theorem onlyWorker (clear : ClearOf s j) :
    Retained (written r q s) j → WorkerHolds r j := by
  rintro ⟨i,tag,v,k,_,live,slot,seen⟩
  by_cases eq : i = 1
  · subst i
    simp only [written,Tasks.Table.put,if_true,Option.some.injEq,Tasks.Thread.live.injEq] at live
    obtain ⟨_,rfl⟩ := live
    exact (clear k slot seen).elim
  exact ⟨i,tag,v,k,eq,by simpa [written,Tasks.Table.put,eq] using live,slot,seen⟩

theorem others (valid : r.tasks.Valid (fun _ _ => True)) (clear : ClearOf s j) :
    Retained (written r q s) j ↔ WorkerHolds r j := by
  refine ⟨onlyWorker clear,?_⟩
  rintro ⟨i,tag,v,k,ne,live,slot,seen⟩
  exact holding valid ne live slot seen

#print axioms clearAfter
#print axioms onlyWorker
#print axioms others
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
