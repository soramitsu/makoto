import HostTaskTermination

/-! Count actual transitions in an executable list of decisions.
    Disabled attempts cost nothing. This bound is independent of
    the length or order of the supplied decision list. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {obs : Obs} {left right : Input} {x y : Answer}
  {parent child : Answer → Prop}

open Tasks.Bound

def count (p : Schema.Program) (left right : Input) :
    List (Decision obs) → Run obs → Nat
  | [],_ => 0
  | d :: ds,.running r =>
    match tick p left right r d with
    | none => count p left right ds (.running r)
    | some out => count p left right ds out + 1
  | _ :: _,_ => 0

variable [DecidableEq (Payload obs)]

theorem measured {test : Payload obs → Prop} {n : Nat} {out : Run obs}
    (ds : List (Decision obs))
    (ok : finishes (machine p (driver left right obs)) test n out) :
    count p left right ds out ≤ n ∧
    finishes (machine p (driver left right obs)) test
      (n - count p left right ds out) (run p left right ds out) := by
  induction ds generalizing n out with
  | nil => simpa only [count,run,Nat.sub_zero] using And.intro (Nat.zero_le n) ok
  | cons d ds ih =>
    cases out with
    | exit => simpa only [count,run,Nat.sub_zero] using And.intro (Nat.zero_le n) ok
    | fault => cases n <;> contradiction
    | running r =>
      cases n with
      | zero => contradiction
      | succ n =>
        rw [count,run]
        cases hit : tick p left right r d with
        | none => exact ih ok
        | some next =>
          obtain ⟨bound,more⟩ := ih (ok.2 _ (steps hit))
          exact ⟨Nat.succ_le_succ bound,by simpa only [Nat.add_sub_add_right] using more⟩

theorem cutoff {test : Payload obs → Prop} {n : Nat} {out : Run obs}
    {ds : List (Decision obs)}
    (ok : finishes (machine p (driver left right obs)) test n out)
    (used : n ≤ count p left right ds out) :
    ∃ v, run p left right ds out = .exit v ∧ test v := by
  have done := (measured ds ok).2
  rw [Nat.sub_eq_zero_of_le used] at done
  cases result : run p left right ds out <;> rw [result] at done <;> try contradiction
  exact ⟨_,rfl,done⟩

#print axioms measured
#print axioms cutoff
end Makoto.S1.HostReserve.VC.Scheduled.Pair
