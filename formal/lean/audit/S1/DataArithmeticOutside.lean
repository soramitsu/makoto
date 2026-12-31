import DataArithmeticMethod

/-! A replacement preserving its declared length leaves the elements
    on both sides of its interval unchanged. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def outside (src lo hi i : Term) : Term :=
  .bin .and (.bin .le (.int 0) lo) (.bin .and (.bin .le lo hi)
    (.bin .and (.bin .le hi (.len src))
      (.bin .and (.bin .le (.int 0) i) (.bin .or (.bin .lt i lo) (.bin .le hi i)))))

def amount (w lo hi : Term) : Term := .bin .eq (.len w) (.bin .sub hi lo)

theorem untouched (d : Image) (xs ys : List Image) (i lo hi : Int)
    (start : 0 ≤ lo) (ordered : lo ≤ hi) (limit : hi ≤ xs.length)
    (size : (ys.length : Int) = hi - lo) (valid : 0 ≤ i)
    (out : i < lo ∨ hi ≤ i) :
    nth d (xs.take lo.toNat ++ ys ++ xs.drop hi.toNat) i = nth d xs i := by
  have count : (xs.take lo.toNat).length = lo.toNat := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have pair : (xs.take lo.toNat ++ ys).length = hi.toNat := by
    rw [List.length_append,count]
    omega
  simp only [nth,if_pos valid]
  rcases out with before | after
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt (by omega)]
  rw [List.getElem?_append_right (by omega),pair,List.getElem?_drop,
    show hi.toNat + (i.toNat - hi.toNat) = i.toNat from by omega]

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {src lo hi i w : Term}

theorem preserved (ty : Schema.Ty) (out : (outside src lo hi i).holds p ρ)
    (size : (amount w lo hi).holds p ρ) :
    (Term.get ty (.splice src lo hi w) i).val p ρ = (Term.get ty src i).val p ρ := by
  simp only [outside,Term.holdsAnd,Term.holdsLe,Term.holdsOr,Term.holdsLt,Term.valInt,
    Term.valLen,Image.numInt] at out
  obtain ⟨start,ordered,limit,valid,out⟩ := out
  have count := congrArg Image.num (Term.holdsEq.mp size)
  simp only [Term.valBin,Term.valLen,Image.numInt,numeric] at count
  simp only [Term.valGet,Term.valSplice,Image.childrenNode]
  exact untouched _ _ _ _ _ _ start ordered limit count valid out

#print axioms untouched
#print axioms preserved
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
