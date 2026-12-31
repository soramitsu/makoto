import DataArithmeticReads
import DataArithmeticLearned
import DataArithmeticOutside

/-! Prove value equalities by explicit evaluation, unchanged splices
    or indexed writes. Use both directions of equality. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def outsideRead (hs : List Term) (es : Edges) (n : Nat) (rhs : Term) : Term → Bool
  | .get ty (.splice src lo hi w) i =>
    decide (amount w lo hi ∈ hs) && boolean es n true (outside src lo hi i) &&
    normal hs (.get ty src i) == rhs
  | _ => false

def congruent (hs : List Term) (es : Edges) (n : Nat) : Term → Bool
  | .bin .and a b => congruent hs es n a && congruent hs es n b
  | .bin .eq a b =>
    let x := normal hs a
    let y := normal hs b
    x == y || outsideRead hs es n y x || outsideRead hs es n x y ||
      chase hs es n 6 a == chase hs es n 6 b
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges} {n : Nat}
    {g : Obligation} {hs : List Term} {t u : Term}

theorem readSame (facts : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es)
    (ok : outsideRead hs es n u t = true) : t.val p ρ = u.val p ρ := by
  unfold outsideRead at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨mem,test⟩,rfl⟩ := ok
  rw [same facts]
  exact preserved _ ((polar edges test).mpr rfl) (facts _ mem)

theorem congruentTrue (facts : Receipts.Agreement.TrueAt p ρ hs) (edges : Ordered p ρ es)
    (ok : congruent hs es n t = true) : t.holds p ρ := by
  fun_induction congruent hs es n t
  · rename_i left right
    exact ⟨left (Bool.and_eq_true_iff.mp ok).1,right (Bool.and_eq_true_iff.mp ok).2⟩
  · rw [Term.holdsEq]
    simp +zetaDelta only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with ((hit | direct) | reverse) | rewritten
    · simpa only [same facts] using congrArg (fun x => Term.val p x ρ) hit
    · simpa only [same facts] using readSame facts edges direct
    · simpa only [same facts] using (readSame facts edges reverse).symm
    simpa only [chased facts edges] using congrArg (fun x => Term.val p x ρ) rewritten
  contradiction

#print axioms readSame
#print axioms congruentTrue
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
