import HostMixedListenArrival
import HostCellMinimumRun

/-! A successful top-level drive pays the same lower bound as a
    nested call. Lift the last return into a fresh parent frame to
    reuse the checked running-step rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Minimum
open Mutex.Accept.Nested.After.Minimum (cert check decrease monotone)
variable {p : Schema.Program} {obs : Machine.Obs} {f : Schema.Func}
    {b : Raw.Budget} {c : Raw.Config Raw.Window} {n k need : Nat}

variable {a : Raw.Advice} {S V E : Type} {engine : Engine S V E}
    {s : S} {out : Answer Raw.Window S V}

theorem last (ok : cert p k need c.live.stack = true)
    (done : (Raw.step Raw.machine p b a c).status = .returned) :
    c.ticks + need ≤ (Raw.step Raw.machine p b a c).state.ticks := by
  cases need with
  | zero => exact monotone ..
  | succ need =>
    cases k with
    | zero => contradiction
    | succ k =>
      let start := Raw.Nesting.lift false c c
      let finish := Raw.Nesting.resume c (Raw.step Raw.machine p b a c).state.ticks
      have step : Raw.step Raw.machine p (Raw.Nesting.budget c b) a start =
          ⟨(Raw.step Raw.machine p b a c).mark,.running,finish⟩ := by
        rw [Raw.Nesting.step,Raw.Nesting.event,done]
        rfl
      have diff : start.saved ≠ finish.saved := by
        intro same
        have len := congrArg List.length same
        change (Raw.Nesting.saved false c c.saved).length = c.saved.length at len
        rw [Raw.Nesting.savedLength] at len
        omega
      have live := congrArg Raw.Event.status step
      change (Raw.step Raw.machine p _ _ start).status = .running at live
      have charged := decrease (c := start) (next := cert p k) (need := need) ok live
      rw [step] at charged
      rcases charged with ⟨_,next⟩|⟨paid,rfl|next⟩
      · exact False.elim (diff next.1)
      · change c.ticks + (Raw.step Raw.machine p b a c).state.ticks =
          c.ticks + c.ticks + 1 at paid
        omega
      · exact False.elim (diff next.1)

theorem lower (ok : cert p k need c.live.stack = true)
    (ran : drive Raw.machine engine p f b n c s = .success out) :
    c.ticks + need ≤ out.state.ticks := by
  induction n generalizing c s out need k with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i d effect
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    · rename_i live none
      cases tail : drive Raw.machine engine p f b n
          (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [tail] at ran; contradiction
      | success q =>
        rw [tail] at ran
        cases ran
        change c.ticks + need ≤ q.state.ticks
        have later := ih (need := 0) (k := 0) rfl tail
        cases need with
        | zero => exact Nat.le_trans (monotone ..) later
        | succ need =>
          cases k with
          | zero => contradiction
          | succ k =>
            rcases decrease (next := cert p k) (need := need) ok live with
              ⟨same,next⟩|⟨paid,rfl|next⟩
            · rw [← same]
              exact ih next.2 tail
            · omega
            · have := ih next.2 tail
              omega
    · rename_i result done some
      split at ran <;> try contradiction
      cases ran
      exact last ok done

#print axioms last
#print axioms lower
end Reader.Limit.Decision.Minimum
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
