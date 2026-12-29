import TaskSelectionRepresentatives

/-! Compute representatives from decoded Core. The default leaves
    external calls and arbitrary mutex callbacks open. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Explore
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {Q V : Type} {obs : Obs} {D : Driver Q V obs}
    {p : Schema.Program} {q : Q} {f : Func} {b : Raw.Budget}
    {n : Nat} {c : Control} {s : State}

def answers (p : Schema.Program) (_D : Driver Q V obs) :
    Answers (Frame Q) V Raw.Full.Fault where
  host
    | .active q f b (n+1) c s =>
      if atTop Raw.machine (Machine.marked p) c.live.stack then none
      else some (representatives p obs q f b n c s)
    | _ => none
  lock _ _ := none

theorem precise : Exact (machine p D) (answers p D) := by
  constructor
  · intro frame predicate k xs issue found
    cases frame <;> try contradiction
    rename_i q f b fuel c s
    cases fuel with
    | zero => contradiction
    | succ n =>
      simp only [answers] at found
      split at found
      · contradiction
      · rename_i clean
        cases found
        simp only [machine,dispatch] at issue
        split at issue
        · contradiction
        · cases issue
          exact destinations D (Bool.eq_false_iff.mpr clean)
  · intros; contradiction

variable [DecidableEq V] {test : V → Bool} {v : Bool}

theorem judged (tag : Nat) (run :
    judge (machine p D) (answers p D) test n (Tasks.initial tag (.task q)) = some v) :
    v = true ↔ Tasks.Bound.finishes (machine p D) (fun x => test x = true)
      n (Tasks.initial tag (.task q)) :=
  Tasks.Selection.Terminal.Search.correct precise run

#print axioms precise
#print axioms judged
end Makoto.S1.HostReserve.VC.Scheduled.Explore
