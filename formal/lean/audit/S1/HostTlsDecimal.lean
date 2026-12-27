import HostWindowRows

/-! Interval derivations for the decimal arithmetic in the TLS entry.
    Each copy must name its defining equation. Every digit is bounded
    as an arbitrary byte. No assumption of a canonical numeral is used. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsMainRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000

inductive Calc where
  | byte (i : Nat)
  | copy (x : Calc) (i : Nat)
  | scale (x : Calc) (factor : Nat)
  | sum (x y : Calc)
  | bias (x : Calc) (amount : Nat)

namespace Calc

def value : Calc → Term
  | .byte i => .var (.free i (.Int .U8))
  | .copy _ i => signed i
  | .scale x n => .bin .mul x.value (.int n)
  | .sum x y => .bin .add x.value y.value
  | .bias x n => .bin .sub x.value (.int n)

def cap : Calc → Nat
  | .byte _ => 255
  | .copy x _ => x.cap
  | .scale x n => x.cap * n
  | .sum x y => x.cap + y.cap
  | .bias x n => x.cap + n

def hypotheses : Calc → List Term
  | x@(.byte _) => [x.value.range .U8]
  | .copy x i => (signed i).eq x.value :: x.hypotheses
  | .scale x _ | .bias x _ => x.hypotheses
  | .sum x y => x.hypotheses ++ y.hypotheses

theorem bounded (x : Calc) {p : Schema.Program} [Meaning] {ρ : Valuation}
    (all : ∀ t ∈ x.hypotheses, t.holds p ρ) :
    -(x.cap : Int) ≤ (x.value.val p ρ).num ∧ (x.value.val p ρ).num ≤ x.cap := by
  induction x with
  | byte i =>
    have bound := rangeHolds.mp (all _ (List.mem_cons_self ..))
    simp only [cap]
    simp [Data.inRange,Data.bits,Data.signed] at bound
    omega
  | copy x i ih =>
    rw [hypotheses,List.forall_mem_cons] at all
    rw [value,cap,show (signed i).val p ρ = x.value.val p ρ from all.1]
    exact ih all.2
  | scale x n ih =>
    obtain ⟨lo,hi⟩ := ih all
    have a := Int.mul_le_mul_of_nonneg_right lo (Int.natCast_nonneg n)
    have b := Int.mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg n)
    simpa only [value,cap,Term.valBin,Term.valInt,Image.numInt,numeric,Int.natCast_mul,Int.neg_mul]
      using And.intro a b
  | sum x y ix iy =>
    simp only [hypotheses,List.mem_append,or_imp,forall_and] at all
    have a := ix all.1
    have b := iy all.2
    simp only [value,cap,Term.valBin,Image.numInt,numeric,Int.natCast_add]
    omega
  | bias x n ih =>
    have a := ih all
    simp only [value,cap,Term.valBin,Term.valInt,Image.numInt,numeric,Int.natCast_add]
    omega

def rule (x : Calc) : Rule := ⟨x.hypotheses,x.value.range .I64⟩

theorem valid (x : Calc) (safe : x.cap < 2^63) : Valid x.rule := by
  intro p m ρ all
  have a := x.bounded all
  rw [rule,rangeHolds]
  simp [Data.inRange,Data.bits,Data.signed]
  omega

end Calc

def digit (i : Nat) := (Calc.byte i).copy (i+1)
def product (i k : Nat) := (digit i).scale k
def total2 := ((product 66 10000).copy 68).sum ((product 70 1000).copy 72)
def total3 := (total2.copy 73).sum ((product 75 100).copy 77)
def total4 := (total3.copy 78).sum ((product 80 10).copy 82)
def total5 := (total4.copy 83).sum (digit 85)
def adjusted := (total5.copy 87).bias 533328

#print axioms Calc.valid
end Makoto.S1.HostLive.StaticFlow.TlsMainRows
