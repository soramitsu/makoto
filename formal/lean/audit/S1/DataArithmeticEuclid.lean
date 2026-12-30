import DataArithmeticDecision

/-! Reconstruct an integer from its quotient and remainder, or
    extract either component of a radix expansion after checking the low digit. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def digit (es : Edges) (n : Nat) (x : Term) (m : Int) :=
  path es n (.int 0) x 0 && path es n x (.int m) (-1)

def identity (vs : List Var) (es : Edges) (n : Nat) : Term → Bool
  | .bin .eq (.bin .add (.bin .mod x (.int a))
      (.bin .mul (.int b) (.bin .div y (.int c)))) z =>
    decide (x = y ∧ x = z ∧ a = b ∧ a = c ∧ 0 < a) && Splicing.scalar vs x
  | .bin .eq (.bin .mod (.bin .add x (.bin .mul (.int m) _)) (.int k)) z =>
    decide (x = z ∧ m = k) && Splicing.scalar vs x && digit es n x m
  | .bin .eq (.bin .div (.bin .add x (.bin .mul (.int m) y)) (.int k)) z =>
    decide (y = z ∧ m = k) && Splicing.scalar vs y && digit es n x m
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {vs : List Var} {es : Edges} {x t : Term} {n : Nat} {m : Int}

theorem bounded (known : Ordered p ρ es) (ok : digit es n x m = true) :
    0 ≤ (x.val p ρ).num ∧ (x.val p ρ).num < m := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  have lo := along known l
  have hi := along known r
  simp only [Term.valInt,Image.numInt] at lo hi
  omega

theorem equalData {z : Int} (typed : Receipts.Fields.Appropriate p ρ vs)
    (yes : Splicing.scalar vs x = true) (eq : z = (x.val p ρ).num) :
    Image.int z = x.val p ρ := by
  rw [eq,← Splicing.scalarImage typed yes]

theorem reconstructed (typed : Receipts.Fields.Appropriate p ρ vs)
    (known : Ordered p ρ es) (ok : identity vs es n t = true) : t.holds p ρ := by
  unfold identity at ok
  split at ok <;> try contradiction
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,rfl,rfl,rfl,_⟩,num⟩ := ok
    simp only [Term.holdsEq,Term.valBin,Term.valInt,Image.numInt,numeric]
    exact equalData typed num (Int.emod_add_mul_ediv _ _)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,num⟩,bounds⟩ := ok
    have range := bounded known bounds
    simp only [Term.holdsEq,Term.valBin,Term.valInt,Image.numInt,numeric]
    apply equalData typed num
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt range.1 range.2]
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,num⟩,bounds⟩ := ok
    have range := bounded known bounds
    simp only [Term.holdsEq,Term.valBin,Term.valInt,Image.numInt,numeric]
    apply equalData typed num
    rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt range.1 range.2,
      Int.zero_add]

#print axioms bounded
#print axioms equalData
#print axioms reconstructed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
