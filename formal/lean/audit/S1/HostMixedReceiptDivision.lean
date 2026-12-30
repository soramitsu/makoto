import HostMixedReceiptOrderedReads

/-! A single positive literal divisor gives an exact integer column.
    Rewrite occurrences including those in read indices and guards.
    The fresh scalar denotes the actual Euclidean quotient at the
    given valuation. Compare native_proof/division.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.OrderedReads

def divide : Term → Option (Term × Int)
  | .bin .div a (.int d) => if d > 0 then some (a,d) else none
  | .bin _ a b => divide a <|> divide b
  | _ => none

def swapOut (a : Term) (d : Int) (q : Term) : Term → Term
  | .bin op u v => if op = .div ∧ u = a ∧ v = .int d then q
    else .bin op (swapOut a d q u) (swapOut a d q v)
  | .test k x => .test k (swapOut a d q x)
  | .not x => .not (swapOut a d q x)
  | .neg x => .neg (swapOut a d q x)
  | .get ty x i => .get ty x (swapOut a d q i)
  | t => t

def fact (a : Term) (d : Int) (q : Term) : Term :=
  let prod := Term.bin .mul (.int d) q
  .bin .and (.bin .le prod a) (.bin .lt a (.bin .add prod (.int d)))

def quotient (a : Term) (d : Int) := Term.bin .div a (.int d)

variable [Meaning] {p : Schema.Program} {ρ σ : Valuation} {a q t : Term} {d : Int} {n : Nat}

theorem preserved (low : t.low n = true) (agree : Agree n ρ σ)
    (atQ : q.sem p σ = (quotient a d).sem p ρ) :
    (swapOut a d q t).sem p σ = t.sem p ρ := by
  induction t <;> try exact (Term.stable low agree).symm
  case bin op x y ih jh =>
    rw [Term.low,Bool.and_eq_true] at low
    rw [swapOut]
    split
    · rename_i yes
      obtain ⟨rfl,rfl,rfl⟩ := yes
      exact atQ
    simp only [Term.sem,ih low.1,jh low.2]
  case get ty x i _ ih =>
    rw [Term.low,Bool.and_eq_true] at low
    simp only [swapOut,Term.sem,Term.stable low.1 agree,ih low.2]
  case test b x ih => simp only [swapOut,Term.sem,ih low]
  case not x ih => simp only [swapOut,Term.sem,ih low]
  case neg x ih => simp only [swapOut,Term.sem,ih low]

theorem bounded (positive : 0 < d) (low : a.low n = true) (agree : Agree n ρ σ)
    (atQ : q.sem p σ = (quotient a d).sem p ρ) :
    (fact a d q).holds p σ := by
  have same : q.val p σ = (quotient a d).val p ρ := congrArg Prod.fst atQ
  simp only [fact,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valBin,Term.valInt,
    Image.numInt,numeric,same,← Term.sameVal low agree,quotient]
  have division := Int.mul_ediv_add_emod (a.val p ρ).num d
  have lo := Int.emod_nonneg (a.val p ρ).num (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos (a.val p ρ).num positive
  omega

end Receipts.OrderedReads

#print axioms Receipts.OrderedReads.preserved
#print axioms Receipts.OrderedReads.bounded
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
