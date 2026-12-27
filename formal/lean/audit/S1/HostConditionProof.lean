import HostConditionStep

/-! Exact generation for both cursors and arbitrary caller stacks.
    Host post-states range over the contract, including permissible
    writes on failure. No choice function is required of a proof. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

theorem plain (room : spent cur b c = false) (site : markedAt cur p c.live.stack = none) :
    all cur p f obs b limit Q (n+1) c m w ↔
      follow cur p b limit Q (all cur p f obs b limit Q n) c w
        (effectAt cur Calls.engine p f m c.live.stack) := by
  rw [← combine]
  apply forall_congr'
  intro rs
  exact single room (unchanged _ (unmarked site))

theorem invalid (room : spent cur b c = false) (site : markedAt cur p c.live.stack = some k)
    (bad : check p m k = none) : ¬ all cur p f obs b limit Q (n+1) c m w := by
  obtain ⟨rs⟩ := possible obs
  intro valid
  specialize valid rs
  obtain ⟨tag,eff⟩ := markedHere (f := f) (m := m) (w := w) (rs := rs) site
  simp [drive,room,eff,perform,tag,bad,accept] at valid

theorem request (room : spent cur b c = false) (site : markedAt cur p c.live.stack = some k)
    (ok : check p m k = some (g,a)) :
    all cur p f obs b limit Q (n+1) c m w ↔
      ∀ out u, HostLive.Post obs a m.live.store w out u →
        follow cur p b limit Q (all cur p f obs b limit Q n) c u (.ok {data := put m out}) := by
  have prep := (checked ok).2.1
  have step (rs : Tape obs) (out : Store) (u : Effects.World)
      (done : HostLive.step p g k obs m.live.store w (rs 0 a).val = some (out,u)) :
      accept limit Q (drive cur (engine obs) p f b (n+1) c ⟨m,w,rs⟩) ↔
        follow cur p b limit Q (suffix cur p f b limit Q n (tail rs)) c u
          (.ok {data := put m out}) := by
    apply single room
    rw [(markedHere site).2,host ok done]
    rfl
  constructor
  · intro h out u post
    apply combine.mp
    intro rest
    obtain ⟨r,done⟩ := (exactStep prep).mpr post
    obtain ⟨tape,head,last⟩ := extend ((completed prep).mp done).1 rest
    rw [← head] at done
    rw [← last]
    exact (step tape out u done).mp (h tape)
  · intro h rs
    obtain ⟨out,u,done⟩ := admitted ok rs w
    have yes := h out u ((exactStep prep).mp ⟨_,done⟩)
    exact (step rs out u done).mpr (combine.mpr yes (tail rs))

theorem equivalent :
    generate cur p f obs b limit Q n c m w ↔ all cur p f obs b limit Q n c m w := by
  have nonempty := possible obs
  induction n generalizing c m w with
  | zero => simp [generate,all,drive,accept,engine]
  | succ n ih =>
    have eq : generate cur p f obs b limit Q n = all cur p f obs b limit Q n :=
      funext fun _ => funext fun _ => funext fun _ => propext ih
    rw [generate,eq,step]
    cases room : spent cur b c with
    | true => simp [all,drive,room,accept,engine]
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases site : markedAt cur p c.live.stack with
      | none => exact (plain room site).symm
      | some k =>
        dsimp only
        cases result : check p m k with
        | none => exact iff_of_false id (invalid room site result)
        | some pair =>
          obtain ⟨g,a⟩ := pair
          exact (request room site result).symm

theorem bounded :
    generate cur p f obs b false Q n c m w ↔ WP cur p f obs b n c m w Q :=
  equivalent.trans total

#print axioms equivalent
#print axioms bounded
end Makoto.S1.HostLive.Machine.VC
