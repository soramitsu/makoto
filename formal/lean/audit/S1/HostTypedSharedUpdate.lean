import HostTypedSharedTimeline

/-! When both cells have been published, the mutex holds bounded
    statistics and the counter holds a U64 residue. This remains true
    on a worker or parent scheduling step, including wake replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace SharedFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


variable {rx tx : Int} {l h g : Registry}

structure Reading (l : Registry) (rx tx : Int) (n : Nat) : Prop where
  mutex : l.read 1 = some ⟨.mutex,2,EchoLock.stats rx tx⟩
  valid : EchoLock.statsValue (EchoLock.stats rx tx) = true
  counter : l.read 2 = some ⟨.atomic,3,Rounds.residue n⟩
  fresh : 2 < l.next

def Grows (l h : Registry) :=
  ∀ rx tx n, Reading l rx tx n →
    ∃ u v k, Reading h u v k ∧ rx ≤ u ∧ tx ≤ v ∧ n ≤ k

theorem Grows.refl (c : Registry) : Grows c c :=
  fun x y n h => ⟨x,y,n,h,Int.le_refl _,Int.le_refl _,Nat.le_refl _⟩

theorem Grows.trans (a : Grows l h) (b : Grows h g) : Grows l g := by
  intro x y n seen
  obtain ⟨_,_,_,middle,px,py,pn⟩ := a _ _ _ seen
  obtain ⟨_,_,_,last,qx,qy,qn⟩ := b _ _ _ middle
  exact ⟨_,_,_,last,Int.le_trans px qx,Int.le_trans py qy,Nat.le_trans pn qn⟩

theorem update (origin : Rounds.Origin p worker q act) (allowed : PoolCounter.Allowed act)
    (add : m.wrap 3 = AtomicWords.add)
    (go : Tasks.Fire m r i tag act (.running t)) : Grows r.cells t.cells := by
  intro x y n seen
  have stats : Rounds.Statistics r x y :=
    ⟨Nat.lt_trans (by decide : 1 < 2) seen.fresh,seen.mutex,seen.valid⟩
  have count := PoolCounter.advance allowed add go
    (show Rounds.Counter r n from ⟨seen.fresh,seen.counter⟩)
  have next : ∃ u v, Rounds.Statistics t u v ∧ x ≤ u ∧ y ≤ v := by
    rcases allowed with ok | ⟨_,rfl⟩
    · obtain ⟨u,v,after,inc,out,_⟩ := Rounds.statsFire origin ok go stats
      exact ⟨u,v,after,inc,out⟩
    cases go
    refine ⟨x,y,⟨stats.fresh,?_,stats.valid⟩,Int.le_refl _,Int.le_refl _⟩
    simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,stats.cell]
  obtain ⟨_,_,after,inc,out⟩ := next
  exact ⟨_,_,_,⟨after.cell,after.valid,count.value,count.fresh⟩,inc,out,Nat.le_add_right _ _⟩

theorem step (origin : Signal.Origins p worker m) (law : PoolCounter.Law m)
    (go : Tasks.Step (Interrupt.driver p level minimum slice worker m) (.running r) (.running t)) :
    Grows r.cells t.cells := by
  cases go with
  | @schedule _ i tag v _ _ fire =>
    simp only [Interrupt.driver,Interrupt.action] at fire
    split at fire
    · unfold Interrupt.receive Interrupt.checked at fire
      split at fire <;> cases fire
      exact Grows.refl _
    rcases Signal.checked p worker m v with keep | ⟨_,done,_⟩
    · rw [show Signal.action p worker v (m.dispatch v) = m.dispatch v from keep] at fire
      exact update (m := Interrupt.driver p level minimum slice worker m)
        (origin v) (law.allowed v) law.add fire
    rw [show Signal.action p worker v (m.dispatch v) = .ret Raw.Full.unit from done] at fire
    cases fire
    exact Grows.refl _

theorem grows (origin : Signal.Origins p worker m) (law : PoolCounter.Law m)
    (run : Tasks.Reachable (Interrupt.driver p level minimum slice worker m) (.running r)
      (.running t)) : Grows r.cells t.cells := by
  generalize finish : Tasks.State.running t = out at run
  induction run generalizing t with
  | refl => cases finish; exact Grows.refl _
  | step _ turn ih =>
    cases finish
    cases turn with
    | schedule live go => exact (ih rfl).trans (step origin law (.schedule live go))

#print axioms Grows.refl
#print axioms Grows.trans
#print axioms update
#print axioms step
#print axioms grows
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
