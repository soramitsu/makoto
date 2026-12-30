import HostScheduleRun
import TaskSelectionTrace

/-! Executable selector witnesses. A continuing run uses exactly
    two admitted choices per cooperative tick. For a program exit
    or Core fault the last decision can end the supplied prefix. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

open Tasks.Selection.Terminal
variable {bytes : List UInt8} {fid depth : Nat} [DecidableEq V]

theorem history {m : Model C V} {n : Nat} {u : Table C V} (steps : Steps m n t u) :
    ∃ ds, ds.length = n ∧ Replay m (.running t) ds (.running u) := by
  induction steps with
  | done => exact ⟨[],rfl,empty.mpr rfl⟩
  | step move _ ih =>
    obtain ⟨d,allowed,one⟩ := Tasks.Selection.Terminal.tick.mp move
    obtain ⟨ds,size,rest⟩ := ih
    exact ⟨d::ds,by simp [size],Tasks.Selection.Terminal.cons.mpr ⟨allowed,_,one,rest⟩⟩

def Agrees (x : System C V) : Tasks.State (Job C V) (Response V) Raw.Trap → Prop
  | .running t => x.pool.stop = .live ∧ Matches x t
  | .exit v => ∃ z, x.pool.stop = .returned z ∧ v = .inr z
  | .fault why => x.pool.stop = .fault why

theorem selectors (ok : check bytes depth fid = some p) (seed : Seed) (xs : List (Answer V)) :
    let z := run cur p b c (initial cur p fid seed) xs
    Supported z ↔ ∃ entry ds result, Raw.beginAt cur p fid = some entry ∧
      Replay (model cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds result ∧
      Agrees z result ∧ (z.pool.stop = .live → ds.length = 2*xs.length) := by
  intro z
  constructor
  · intro pass
    obtain ⟨entry,hit,out⟩ := fromCore ok seed xs pass
    change Outcome (model cur p b) (first entry) z at out
    unfold Outcome at out
    cases state : z.pool.stop <;> rw [state] at out
    · obtain ⟨q,t,start,steps,_,same,_⟩ := projection ok seed xs state
      obtain ⟨ds,len,ran⟩ := history steps
      exact ⟨q,ds,.running t,start,ran,⟨state,same⟩,fun _ => len⟩
    · rename_i v
      obtain ⟨ds,ran⟩ := exactReplay.mp out
      exact ⟨entry,ds,.exit (.inr v),hit,ran,⟨v,state,rfl⟩,by simp⟩
    · rename_i why
      obtain ⟨ds,ran⟩ := exactReplay.mp out
      exact ⟨entry,ds,.fault why,hit,ran,state,by simp⟩
    · contradiction
    · contradiction
  · rintro ⟨_,_,result,_,_,agree,_⟩
    cases result with
    | running t =>
      change z.pool.stop = .live ∧ _ at agree
      simp [Supported,agree.1]
    | exit v =>
      obtain ⟨_,returned,_⟩ := agree
      simp [Supported,returned]
    | fault why =>
      change z.pool.stop = .fault why at agree
      simp [Supported,agree]

#print axioms history
#print axioms selectors
end Makoto.S1.Cooperative.Network.Registry.Simulation
