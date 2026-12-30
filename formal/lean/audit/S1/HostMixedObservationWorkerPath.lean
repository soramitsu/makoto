import HostMixedObservationStable
import HostCellContinuousRound

/-! Ordinary worker instructions retain the input tape and successful
    host reads consume one answer. Every finite worker path therefore
    preserves the projection, without a premise on reachability. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex.Accept
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle}
variable {m u : Machine.Memory emptyObs} {d : Machine.Change emptyObs}
    {stmt : StmtKind} {stack : Raw.Spine Raw.Window} {c y : WorkerTurn.Config}

theorem workerPerform (ok : Machine.perform p m stmt = .ok d) :
    d.data.tape = m.tape ∨ d.data.tape = Machine.tail m.tape := by
  unfold Machine.perform at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> cases ok
    exact .inr rfl
  unfold Machine.ordinary at ok
  split at ok <;> cases ok
  exact .inl rfl

theorem workerEffect (ok : effectAt Raw.machine Continuous.eng p f m stack = .ok d) :
    d.data.tape = m.tape ∨ d.data.tape = Machine.tail m.tape := by
  cases stack with
  | nil => contradiction
  | cons a tail =>
    cases a with
    | block cursor =>
      simp only [effectAt] at ok
      split at ok
      · exact workerPerform ok
      · cases ok; exact .inl rfl
    | loop _ phase _ =>
      cases phase with
      | head =>
        simp only [effectAt,Continuous.eng,Machine.engine,Machine.ordinary] at ok
        split at ok <;> cases ok
        exact .inl rfl
      | top | body => cases ok; exact .inl rfl

theorem workerSuffix (ok : Live Raw.machine Continuous.eng p f b n c m y u) :
    ∃ k ≤ n, u.tape = fun j => m.tape (k+j) := by
  induction ok with
  | here => exact ⟨0,Nat.le_refl _,by simp⟩
  | more go _ ih =>
    obtain ⟨k,le,eq⟩ := ih
    rcases workerEffect go.1 with kept | consumed
    · exact ⟨k,by omega,by rw [eq,kept]⟩
    refine ⟨k+1,by omega,?_⟩
    rw [eq,consumed]
    funext j
    simp only [Machine.tail]
    rw [show k+j+1 = k+1+j by omega]

theorem Stable.workerPath (h : Stable q)
    (ok : Continuous.Path p f b n q.ctrl q.data.host w.ctrl w.data.host) : Stable w := by
  obtain ⟨_,_,suffix⟩ := workerSuffix ok.live
  exact h.suffix suffix

#print axioms workerPerform
#print axioms workerEffect
#print axioms workerSuffix
#print axioms Stable.workerPath
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
