import HostMixedSoloParent
import HostWorkerSignalBound

/-! Recover every continuing transition, including the actual
    mutex answer. With these origins a callback's result does not
    depend on its allocation stream. Only spawn needs two choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

theorem recover (law : Origins p b m)
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    ∃ yes, select p b m r i tag q yes = some t := by
  have orig := law q
  unfold Continuous.Signal.select
  generalize m.dispatch q = a at orig fire ⊢
  cases fire with
  | next | newCell | spawnNo => exact ⟨false,rfl⟩
  | spawnYes => exact ⟨true,rfl⟩
  | host => contradiction
  | finish worker => exact ⟨false,by simp [Tasks.Selection.next,worker]⟩
  | join done => exact ⟨false,by simp [Tasks.Selection.next,resultAt_iff.mpr done]⟩
  | intoInner found | atomic found =>
    exact ⟨false,by simp [Tasks.Selection.next,readCell_iff.mpr found]⟩
  | @withLock j ty call old oracle after result found body =>
    obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := orig
    change Continuous.pay p (Nested.After.PostCount.allowance b d.node)
      d.request old = .ok (after,result) at body
    exact ⟨false,by simp [lockAnswer,plan,inspected,readCell_iff.mpr found,body,
      Tasks.Selection.next]⟩

theorem exactChoice (law : Origins p b m) :
    Tasks.Fire m r i tag (m.dispatch q) (.running t) ↔
      select p b m r i tag q false = some t ∨ select p b m r i tag q true = some t := by
  constructor
  · intro fire
    obtain ⟨yes,hit⟩ := recover law fire
    cases yes
    · exact .inl hit
    · exact .inr hit
  rintro (h|h) <;> exact Continuous.Signal.selected law h


#print axioms recover
#print axioms exactChoice
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
