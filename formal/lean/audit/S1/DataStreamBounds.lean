import DataStreamGuardFacts
import DataStreamPaths
import HostMixedReceiptBounds

/-! Prove inequalities on original numeric expressions from the
    selected branch facts. Positive conjunctions can be unpacked.
    An implication's premise is available only inside its consequent. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def bounds (rounds : Nat) (hs : List Term) : Term → Bool
  | .bin .le x y => reaches (network hs) rounds (edge x y 0)
  | .bin .lt x y => reaches (network hs) rounds (edge x y (-1))
  | .bin .ge x y => reaches (network hs) rounds (edge y x 0)
  | .bin .gt x y => reaches (network hs) rounds (edge y x (-1))
  | .bin .and a b => bounds rounds hs a && bounds rounds hs b
  | .bin .or a b => bounds rounds hs a || bounds rounds hs b
  | .bin .imp a b => bounds rounds (Receipts.Intervals.pieces a ++ hs) b
  | _ => false

def accept (rounds : Nat) (g : Obligation) : Bool :=
  let hs := g.hyps.flatMap Receipts.Intervals.pieces
  bounds rounds hs (reduce hs g.claim)

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
  {hs : List Term} {x : Term} {rounds : Nat} {g : Obligation}

theorem entailed (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : bounds rounds hs x = true) : x.holds p ρ := by
  fun_induction bounds rounds hs x
  case case1 => exact le.mp (reached (justified facts) ok)
  case case2 => exact lt.mp (reached (justified facts) ok)
  case case3 => exact le.mp (reached (justified facts) ok)
  case case4 => exact lt.mp (reached (justified facts) ok)
  case case5 left right =>
    rw [Bool.and_eq_true] at ok
    exact ⟨left facts ok.1,right facts ok.2⟩
  case case6 left right =>
    exact Or.imp (left facts) (right facts) (Bool.or_eq_true_iff.mp ok)
  case case7 step =>
    intro premise
    apply step _ ok
    intro h mem
    rcases List.mem_append.mp mem with left|right
    · exact Receipts.Intervals.implied premise _ left
    exact facts _ right
  all_goals contradiction

theorem valid (ok : accept rounds g = true) : g.Valid p := by
  intro ρ _ supplied
  let hs := g.hyps.flatMap Receipts.Intervals.pieces
  have facts : ∀ h ∈ hs, h.holds p ρ := by
    intro h mem
    obtain ⟨t,atT,inside⟩ := List.mem_flatMap.mp mem
    exact Receipts.Intervals.implied (supplied _ atT) _ inside
  have yes := entailed (x := reduce hs g.claim) (rounds := rounds) facts ok
  unfold Term.holds at *
  rw [preserves facts] at yes
  exact yes

#print axioms entailed
#print axioms valid
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
