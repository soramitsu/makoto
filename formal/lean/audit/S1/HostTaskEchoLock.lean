import HostTaskLarger
import HostCellRelaySocketMachine

/-! Echo lock continuations receive a private callback charge.
    Reconstruct the control path to that exact receipt from the
    actual old cell and the successful call, including the final
    unlock switch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}

open Mutex.Accept.Continuous

variable {d : Lock} {old new : EchoLock.V} {ticks : Nat}

theorem unlockPassage {choices : List Advice}
    (unlock : EchoLock.Context.Unlock Raw.machine p b s z choices) :
    Passage p b s z := by
  obtain ⟨before,last,middle,_,run,yes,eq⟩ := unlock
  rw [← eq]
  exact Passage.running run (.one (by rw [yes];rfl))

theorem lockPassage (checked : Reached p b n w d)
    (update : Update p b d old new ticks) :
    Passage p b w.ctrl (Mutex.Accept.Continuous.back d ticks).ctrl := by
  obtain ⟨_,_,path⟩ := checked.path
  obtain ⟨code,out,_,_,invoked,unlock⟩ := update.proof
  have enters : Passage p b d.node.ctrl (EchoLock.child d.parent code) := by
    have step : Passage p b d.node.ctrl (Raw.step Raw.machine p b {} d.node.ctrl).state :=
      .one (by rw [invoked];rfl)
    rw [invoked] at step
    exact step
  exact Passage.prefix path.live (enters.join (unlockPassage unlock))

theorem lockReplies (up : Contains big b) (found : Mutex.Accept.Continuous.inspect p b n w = some d) :
    OnReplies p big m w (.withLock d.request.id 2 (call p b d)) := by
  have checked := Mutex.Accept.Continuous.reached found
  intro old cell answers new reply body
  obtain ⟨kind,_,valid⟩ := cell
  have original : StatsRefinement.Valid p 2 old := by
    cases kind
    · exact valid
    simp at valid
  obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural checked.recognized
  obtain ⟨r,s,rfl,hr,hs,le⟩ := (StatsRefinement.valid_iff shape.stats).mp original
  have good : EchoLock.statsValue (EchoLock.stats r s) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hr,hs⟩,decide_eq_true le⟩
  obtain ⟨x,y,ticks,_,_,_,_,update⟩ := charged checked good
  change pay p _ d.request (EchoLock.stats r s) = _ at body
  rw [update.paid] at body
  cases body
  rw [resumes]
  exact (lockPassage checked update).larger up

#print axioms unlockPassage
#print axioms lockPassage
#print axioms lockReplies
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
