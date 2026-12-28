import HostTaskStep

/-! Every local rule implies the corresponding safety and handle
    obligations of the shared scheduler. Host and allocation choices
    remain unrestricted when the scheduler resumes a call. -/
namespace Makoto.S1.HostReserve.VC.Scheduled
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V : Type} {p : Schema.Program} {obs : Obs} {q : Q} {tag : Tasks.Tag}

variable {D : Driver Q V obs} {S : Spec Q V} {f : Func} {b : Raw.Budget}
  {c : Control} {s : State} {n : Nat} {limit : Bool}

variable [DecidableEq V]

theorem validStep (ok : rules p D S) (t : Frame Q) (inv : holds p D S tag t) :
    (dispatch p D t).goals (machine p D) (spec p D S) tag ∧
      Transfer (rights S.permits) (machine p D) t (dispatch p D t) ∧
      Replies (dispatch p D t) := by
  cases t with
  | failed => contradiction
  | delivered q r => exact ⟨inv.1,inv.2,trivial⟩
  | task q =>
    have issue := ok tag q inv
    rw [dispatch]
    cases cmd : D.issue q <;> rw [cmd] at issue
    · exact ⟨sameGoals.mpr issue.1,sameTransfer.mpr issue.2.1,sameReplies.mpr issue.2.2⟩
    · exact ⟨initial issue,retain,trivial⟩
  | active q f b fuel c s =>
    obtain ⟨limit,stops,gen⟩ := inv
    cases fuel with
    | zero => exact ⟨stops gen,fun _ h => h,trivial⟩
    | succ n =>
      rw [generate,step] at gen
      rw [dispatch]
      split
      · rename_i end'
        rw [if_pos end'] at gen
        exact ⟨stops gen,fun _ h => h,trivial⟩
      · rename_i more
        rw [if_neg more] at gen
        obtain ⟨x,_⟩ := D.covers (false,fallback obs)
        refine ⟨?_,?_,⟨x,trivial⟩⟩
        · intro y _
          exact holdNext stops (gen (D.sample y).1 (D.sample y).2)
        · intro y _
          exact keepNext

theorem derived (ok : rules p D S) :
    Tasks.AllGoals (machine p D) (spec p D S) ∧
    Tasks.Rights.Policy (rights S.permits) (machine p D) (spec p D S) ∧
    Responsive (machine p D) (spec p D S) :=
  ⟨fun _ t h => (validStep ok t h).1,fun _ t h => (validStep ok t h).2.1,
    fun _ t h => (validStep ok t h).2.2⟩

def Correct (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V) (tag : Tasks.Tag) (q : Q) :=
  ∀ out, Tasks.Reachable (machine p D) (Tasks.initial tag (.task q)) out →
    out.valid (spec p D S) tag ∧ SafeProgress (rights S.permits) (machine p D) (spec p D S) tag out

theorem sound (ok : rules p D S) (entry : S.frame tag q) (empty : Empty S.permits q) :
    Correct p D S tag q := by
  obtain ⟨goals,policy,responsive⟩ := derived ok
  have first : (spec p D S).frame tag (.task q) := entry
  intro out run
  exact ⟨Tasks.sound goals first out run,soundness goals policy responsive first empty run⟩

#print axioms sound
end Makoto.S1.HostReserve.VC.Scheduled
