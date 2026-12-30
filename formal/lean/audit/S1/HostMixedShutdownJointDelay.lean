import HostMixedShutdownJointPrefix
import HostMixedShutdownJointPoll

/-! Project other selections and checked notifications through the retiring driver. A posted permit preserves the active return frame. -/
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

variable {i tag : Nat} {ks : List Turn} {n : Nat}

theorem selectWorker (law : Signal.Origins p worker m) (other : i ≠ 1)
    (hit : Signal.turn p worker m j i yes = some u) :
    Delay (Signal.retiring p worker m) j.pool (.running u.pool) ∧ u.main = j.main := by
  obtain ⟨same,tag,q,active,_,fire⟩ := Signal.ordinary law hit
  refine ⟨Delay.other .start other active ?_,same⟩
  rcases Signal.checked p worker m q with kept|⟨invalid,_⟩
  · rw [kept]
    exact Growth.transfer (m := m) rfl fire
  rw [invalid] at fire
  cases fire

theorem signalWorker (hit : Signal.notify p worker m j i = some u) :
    Delay (Signal.retiring p worker m) j.pool (.running u.pool) ∧
      u.main = Cooperative.unpark codes j.main := by
  have post := Signal.signalled hit
  refine ⟨?_,post.wake⟩
  rw [post.after]
  simp only [Signal.notify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i q live
  split at hit <;> try contradiction
  rename_i bad
  simp only [Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨c,mem,next,send,z,last,_⟩ := hit
  have finish : Signal.finish p worker q = some z := by
    simp only [Signal.send,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at send
    obtain ⟨_,_,_,_,run,rfl,rfl,_⟩ := send
    exact Option.bind_eq_some_iff.mpr ⟨(_, _),run,last⟩
  exact Delay.other .start post.worker live
    (((Signal.completion live post.worker bad finish).1 _).mpr rfl)

theorem delayed (law : Signal.Origins p worker m) (active : Cooperative.Active j.main)
    (silent : background k = true)
    (hit : step p level minimum slice worker m j now k = some u) :
    Delay (Signal.retiring p worker m) j.pool (.running u.pool) ∧ Cooperative.Active u.main := by
  rw [independent silent p level minimum slice worker worker] at hit
  cases k with
  | select i grant =>
    obtain ⟨path,same⟩ := selectWorker (yes := grant) law (bne_iff_ne.mp silent) hit
    exact ⟨path,same.symm ▸ active⟩
  | signal i =>
    obtain ⟨path,same⟩ := signalWorker (i := i) hit
    refine ⟨path,?_⟩
    simp [same,Cooperative.unpark,Cooperative.Active,active.1,active.2.1,active.2.2]
  | _ => contradiction

theorem prefixDelay (law : Signal.Origins p worker m) (active : Cooperative.Active j.main)
    (workers : (ks.map Prod.snd).all background = true)
    (hit : replay p level minimum slice worker m j ks = some (u,n)) :
    Delay (Signal.retiring p worker m) j.pool (.running u.pool) ∧ Cooperative.Active u.main := by
  induction ks generalizing j n with
  | nil => cases hit; exact ⟨.start,active⟩
  | cons turn ks ih =>
    obtain ⟨now,k⟩ := turn
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at workers
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨a,first,_,_,rest,rfl,rfl⟩ := hit
    obtain ⟨head,kept⟩ := delayed law active workers.1 first
    obtain ⟨tail,final⟩ := ih kept workers.2 rest
    exact ⟨head.append tail,final⟩

#print axioms selectWorker
#print axioms signalWorker
#print axioms delayed
#print axioms prefixDelay
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
