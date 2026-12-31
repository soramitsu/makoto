import DataArithmeticCases

/-! Reassociate and cancel additive terms. Both outer expressions
    must denote integers before a numeric identity can imply data equality. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Tally where
  pos : List Term
  neg : List Term
  value : Int

def tally : Term → Tally
  | .bin .add a b =>
    let x := tally a
    let y := tally b
    ⟨x.pos ++ y.pos,x.neg ++ y.neg,x.value + y.value⟩
  | .bin .sub a b =>
    let x := tally a
    let y := tally b
    ⟨x.pos ++ y.neg,x.neg ++ y.pos,x.value - y.value⟩
  | .neg a => ⟨(tally a).neg,(tally a).pos,-(tally a).value⟩
  | .int i => ⟨[],[],i⟩
  | t => ⟨[t],[],0⟩

def integer : Term → Bool
  | .bin .. | .neg .. | .int .. | .len .. | .word .. | .pow .. | .tag .. => true
  | _ => false

def balanced (a b : Term) : Bool :=
  let x := tally a
  let y := tally b
  integer a && integer b && x.value == y.value &&
    (x.pos ++ y.neg).isPerm (x.neg ++ y.pos)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {a b : Term}

noncomputable def total (p : Schema.Program) (ρ : Valuation) (ts : List Term) :=
  (ts.map fun t => (t.val p ρ).num).sum

theorem preserved {xs ys : List Term} (h : xs.Perm ys) : total p ρ xs = total p ρ ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih | swap => simp [total] at *; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem totaled (t : Term) : (t.val p ρ).num =
    total p ρ (tally t).pos - total p ρ (tally t).neg + (tally t).value := by
  fun_induction tally t <;>
    simp +zetaDelta [total,numeric,List.sum_append] at * <;> omega

theorem numericImage (ok : integer a = true) : a.val p ρ = .int (a.val p ρ).num := by
  cases a <;> first | rfl | contradiction

theorem equal (ok : balanced a b = true) : a.val p ρ = b.val p ρ := by
  simp only [balanced,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ok
  obtain ⟨⟨⟨left,right⟩,offsets⟩,matched⟩ := ok
  have e := preserved (p := p) (ρ := ρ) matched
  have x := totaled (p := p) (ρ := ρ) a
  have y := totaled (p := p) (ρ := ρ) b
  simp only [total,List.map_append,List.sum_append] at e x y
  rw [numericImage left,numericImage right]
  have same : (a.val p ρ).num = (b.val p ρ).num := by omega
  rw [same]

#print axioms preserved
#print axioms totaled
#print axioms numericImage
#print axioms equal
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
