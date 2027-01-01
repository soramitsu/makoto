import DataArithmeticUnion

/-! Use established negative comparisons to rule out an antecedent.
    Check either polarity of an equivalence against actual known facts. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def literal (hs : List Term) (b : Bool) (t : Term) :=
  decide ((if b then t else .not t) ∈ hs) || Receipts.Consequences.check [] b t

def guardProof (hs : List Term) (n : Nat) : Term → Bool
  | .bin .iff a b =>
    (literal hs true a && literal hs true b) || (literal hs false a && literal hs false b)
  | .bin .imp a _ => boolean (Ranges.network hs) n false a
  | _ => false

def leaf (n : Nat) (g : Obligation) :=
  covers g || (g.hyps.length ≤ 50 &&
    (guardProof (g.hyps ++ Receipts.Agreement.facts g.hyps) n g.claim ||
      Receipts.Agreement.supports g.hyps (.prop false)))

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}
    {t : Term} {hs : List Term} {n : Nat} {b : Bool}

theorem literalTrue (facts : Receipts.Agreement.TrueAt p ρ hs)
    (ok : literal hs b t = true) : t.holds p ρ ↔ b = true := by
  rcases Bool.or_eq_true_iff.mp ok with mem | concrete
  · have yes := facts _ (of_decide_eq_true mem)
    cases b <;> simp_all
  exact Receipts.Consequences.checked Receipts.Consequences.vacant concrete

theorem justifiedGuard (facts : Receipts.Agreement.TrueAt p ρ hs)
    (ok : guardProof hs n t = true) : t.holds p ρ := by
  unfold guardProof at ok
  split at ok <;> try contradiction
  · rw [Term.holdsIff]
    simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ⟨a,b⟩ | ⟨a,b⟩ <;>
      exact (literalTrue facts a).trans (literalTrue facts b).symm
  exact fun yes => False.elim (Bool.false_ne_true
    ((polar (Ranges.justified facts) ok).mp yes))

theorem leafValid (ok : leaf n g = true) : g.Valid p := by
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with direct | ⟨_,viaGuards | impossible⟩
  · exact covered direct
  · intro ρ _ facts
    apply justifiedGuard _ viaGuards
    intro x mem
    rcases List.mem_append.mp mem with old | more
    · exact facts x old
    exact Receipts.Agreement.derived facts x more
  intro ρ _ facts
  exact False.elim (Bool.false_ne_true (Receipts.Agreement.supported facts impossible))

#print axioms literalTrue
#print axioms justifiedGuard
#print axioms leafValid
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
