import HostMixedShutdownJointReplay

/-! Worker turns and notification do not inspect the listener's
    time allowance. A worker prefix has the same endpoint with
    a rolling clock as with any fixed listener clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

variable {n : Nat} {ks : List Turn}

def background : Signal.Choice → Bool
  | .select i _ => i != 1
  | .signal _ => true
  | _ => false

theorem independent (silent : background k = true) (p : Schema.Program)
    (level minimum slice : Nat) (worker b : Raw.Budget) (m : Mutex.Machine)
    (j : Signal.Joint) (now : Nat) :
    step p level minimum slice worker m j now k = Signal.step p worker b m j k := by
  cases k with
  | select i yes =>
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => contradiction
      | succ i => rfl
  | signal => rfl
  | _ => contradiction

theorem samePrefix (workers : (ks.map Prod.snd).all background = true)
    (p : Schema.Program) (level minimum slice : Nat) (worker b : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :
    (replay p level minimum slice worker m j ks).map Prod.fst =
      Signal.play p worker b m j (ks.map Prod.snd) := by
  induction ks generalizing j with
  | nil => rfl
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at workers
    obtain ⟨first,rest⟩ := workers
    rw [replay,List.map_cons,Signal.play,independent first p level minimum slice worker b]
    cases Signal.step p worker b m j k with
    | none => rfl
    | some u =>
      simp only [Option.bind_eq_bind,Option.bind_some,← ih rest]
      cases replay p level minimum slice worker m u ks <;> rfl

theorem workersTrace (workers : (ks.map Prod.snd).all background = true)
    (hit : replay p level minimum slice worker m j ks = some (u,n))
    (law : Signal.Origins p worker m) (b : Raw.Budget) :
    Signal.Trace p worker b m j (ks.map Prod.snd) u := by
  apply Signal.played law
  rw [← samePrefix workers p level minimum slice worker b,hit]
  rfl

#print axioms independent
#print axioms samePrefix
#print axioms workersTrace
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
