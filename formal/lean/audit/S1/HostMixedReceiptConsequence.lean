import HostMixedReceiptLearn

/-! Equality transfer, recorded decisions and positive conjuncts can
    discharge a consequent or contradict the new branch assumption.
    No condition is learned from an unproved disjunction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

def obvious (s : List Term) (t : Term) : Bool :=
  decide (t ∈ s) || Consequences.check Consequences.blank true t

def terminal (s : List Term) (t : Term) : Bool :=
  let q := formula s t
  obvious s t || obvious s q || obvious s (formula s q)

def finish (s : List Term) : Term → Bool
  | .bin .and a b => finish s a && finish s b
  | t => terminal s t

def impossible (s : List Term) : Term → Bool
  | .not a => decide (a ∈ s)
  | .bin .lt a b | .bin .gt a b | .bin .ne a b => decide (a = b)
  | _ => false

def clash (s : List Term) (t : Term) : Bool :=
  impossible s t || impossible s (formula s t)

def conclude (hs : List Term) (target : Term) : Bool :=
  let s := facts hs
  finish s target || s.any (clash s)

def implies (hs : List Term) : Term → Bool
  | .bin .imp a b => conclude (Intervals.pieces a ++ hs) b
  | t => conclude hs t

def prove (g : Obligation) : Bool :=
  let hs := (Intervals.split g).hyps
  decide (hs.length ≤ 384) && implies hs g.claim

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : List Term} {t : Term}

theorem evident (known : TrueAt p ρ s) (ok : obvious s t = true) : t.holds p ρ := by
  simp only [obvious,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with seen | yes
  · exact known _ seen
  exact (Consequences.checked Consequences.vacant yes).mpr rfl

theorem accepted (known : TrueAt p ρ s) (ok : terminal s t = true) : t.holds p ρ := by
  simp only [terminal,Bool.or_eq_true] at ok
  rcases ok with (l | r) | twice
  · exact evident known l
  · exact (sameTruth known _).mp (evident known r)
  exact (sameTruth known _).mp ((sameTruth known _).mp (evident known twice))

theorem finished (known : TrueAt p ρ s) (ok : finish s t = true) : t.holds p ρ := by
  induction t <;> try exact accepted known ok
  case bin op a b ih jh =>
    cases op <;> try exact accepted known ok
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
    exact ⟨ih l,jh r⟩

theorem consistent (known : TrueAt p ρ s) (yes : t.holds p ρ) (hit : impossible s t = true) :
    False := by
  unfold impossible at hit
  split at hit <;> try contradiction
  · exact yes (known _ (of_decide_eq_true hit))
  all_goals obtain rfl := of_decide_eq_true hit <;> simp at yes

theorem concluded (known : TrueAt p ρ s) (ok : conclude s t = true) : t.holds p ρ := by
  have current := derived known
  simp only [conclude,clash,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with hit | ⟨a,inside,old | new⟩
  · exact finished current hit
  · exact False.elim (consistent current (current _ inside) old)
  exact False.elim (consistent current ((sameTruth current a).mpr (current _ inside)) new)

theorem implied (known : TrueAt p ρ s) (ok : implies s t = true) : t.holds p ρ := by
  unfold implies at ok
  split at ok
  · intro yes
    apply concluded _ ok
    intro h m
    rcases List.mem_append.mp m with left | right
    · exact Intervals.implied yes _ left
    exact known _ right
  exact concluded known ok

theorem valid {g : Obligation} (yes : prove g = true) : g.Valid p := by
  apply Intervals.combined
  intro _ _ known
  exact implied known ((Bool.and_eq_true _ _).mp yes).2

end Receipts.Agreement

#print axioms Receipts.Agreement.evident
#print axioms Receipts.Agreement.accepted
#print axioms Receipts.Agreement.finished
#print axioms Receipts.Agreement.consistent
#print axioms Receipts.Agreement.concluded
#print axioms Receipts.Agreement.implied
#print axioms Receipts.Agreement.valid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
