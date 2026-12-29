import HostFiniteDivBranch

/-! The signed quotient and remainder keep both definedness cases.
    A successful result must carry the corresponding truncating value. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def wide : Rule := ⟨[],[(i 1).range .I32],(i 1).range .I64⟩
def nonzero : Rule := ⟨vars,[app 0 (i 0) (i 1)],(i 1).ne (.int 0)⟩
def safeQ : Rule := ⟨vars,quotientGuard ++ [off 8],domainTest⟩
def safeR : Rule := ⟨vars,remGuard ++ [off 10],domainTest⟩
def zeroQ : Rule := ⟨vars,[zeroTest,on 2,(r 3).eq absent],contract .quotient (i 0) (i 1) (r 3)⟩
def minQ : Rule := ⟨vars,quotientGuard ++ [on 8,(r 9).eq absent],
  contract .quotient (i 0) (i 1) (r 9)⟩
def successQ : Rule := ⟨vars,quotientGuard ++ [off 8,
  (i 10).eq (.bin .tdiv (i 0) (i 1)),(r 11).eq (present (i 10))],
  contract .quotient (i 0) (i 1) (r 11)⟩
def postR : Rule := ⟨vars,remGuard ++ [
  (on 10).imp ((r 11).eq absent),
  (off 10).imp ((i 12).eq (.bin .tmod (i 0) (i 1))),
  (off 10).imp ((r 13).eq (present (i 12))),
  (on 10).imp ((r 14).eq (r 11)),(off 10).imp ((r 14).eq (r 13))],
  contract .remainder (i 0) (i 1) (r 14)⟩

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {n d : Int}

theorem widen : wide.Valid p := by
  intro ρ _ facts
  have small := rangeHolds.mp (facts _ List.mem_cons_self)
  apply rangeHolds.mpr
  simp [Data.inRange,Data.bits,Data.signed] at small ⊢
  omega

theorem guarded (law : Equations) : nonzero.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  have guard : Meaning.truth 0 [ρ (.free 0 intTy),ρ (.free 1 intTy)] := facts _ List.mem_cons_self
  rw [left,right,law.defined] at guard
  change ρ (.free 1 intTy) ≠ Image.int 0
  rw [right]
  simpa [Image.int] using guard.1

theorem safe (left : ρ (.free 0 intTy) = .int n) (right : ρ (.free 1 intTy) = .int d)
    (yes : legal n d) : domainTest.holds p ρ := by
  simpa [domainTest,overflow,i,left,right,Image.int,legal] using yes

theorem safeQuot : safeQ.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  obtain ⟨steps,final⟩ := appendFacts.mp facts
  obtain ⟨ne,flag⟩ := quotientValue left right steps
  exact safe left right ⟨ne,offEq.mp (flag.symm.trans (final _ List.mem_cons_self))⟩

theorem safeRem : safeR.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  obtain ⟨steps,final⟩ := appendFacts.mp facts
  have flag := remValue left right steps
  exact safe left right (Classical.byContradiction
    (offEq.mp (flag.symm.trans (final _ List.mem_cons_self))))

theorem zeroQuot (law : Equations) : zeroQ.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  change Facts p ρ [zeroTest,on 2,(r 3).eq absent] at facts
  simp only [splitFacts] at facts
  obtain ⟨test,yes,held,_⟩ := facts
  have zero := onEq.mp ((zeroValue right test).symm.trans yes)
  exact (noneContract (p := p) (ρ := ρ) (t := r 3) (x := i 0) (y := i 1)
    law .quotient held left right).mpr (fun h => h.1 zero)

theorem minQuot (law : Equations) : minQ.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  obtain ⟨steps,final⟩ := appendFacts.mp facts
  obtain ⟨_,flag⟩ := quotientValue left right steps
  obtain ⟨set,held,_⟩ := splitFacts.mp final |>.imp_right splitFacts.mp
  exact (noneContract (p := p) (ρ := ρ) (t := r 9) (x := i 0) (y := i 1)
    law .quotient held left right).mpr (fun h => h.2 (onEq.mp (flag.symm.trans set)))

private theorem stored {a : Part} {src dst : Nat}
    (left : ρ (.free 0 intTy) = .int n) (right : ρ (.free 1 intTy) = .int d)
    (evaluated : ((i src).eq (.bin a.op (i 0) (i 1))).holds p ρ)
    (wrap : ((r dst).eq (present (i src))).holds p ρ) :
    (r dst).val p ρ = .node .some [.int (a.result n d)] := by
  rw [Term.holdsEq] at evaluated wrap
  rw [wrap]
  simp only [present,Term.valCons,Term.valNil,Term.valNode,Image.childrenNode,evaluated]
  simp only [Term.valBin,i,Term.valVar,left,right,Image.numInt,Part.result]

theorem goodQuot (law : Equations) : successQ.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  obtain ⟨steps,final⟩ := appendFacts.mp facts
  obtain ⟨ne,flag⟩ := quotientValue left right steps
  simp only [splitFacts] at final
  obtain ⟨clear,evaluated,wrap,_⟩ := final
  have held := stored (a := .quotient) left right evaluated wrap
  exact (someContract (x := i 0) (y := i 1) law .quotient held
    (n := n) (d := d) left right).mpr ⟨⟨ne,offEq.mp (flag.symm.trans clear)⟩,rfl⟩

theorem goodRem (law : Equations) : postR.Valid p := by
  intro ρ typed facts
  obtain ⟨n,d,left,right⟩ := integers typed
  obtain ⟨steps,final⟩ := appendFacts.mp facts
  have flag := remValue left right steps
  simp only [splitFacts,Term.holdsImp] at final
  obtain ⟨fail,evaluated,wrap,yes,no,_⟩ := final
  by_cases valid : legal n d
  · have clear : (off 10).holds p ρ := flag.trans (offEq.mpr (not_not_intro valid))
    have eq := stored (a := .remainder) left right (evaluated clear) (wrap clear)
    have held := (Term.holdsEq.mp (no clear)).trans eq
    exact (someContract (x := i 0) (y := i 1) law .remainder held
      (n := n) (d := d) left right).mpr ⟨valid,rfl⟩
  · have set : (on 10).holds p ρ := flag.trans (onEq.mpr valid)
    have held := (Term.holdsEq.mp (yes set)).trans (Term.holdsEq.mp (fail set))
    exact (noneContract (p := p) (ρ := ρ) (t := r 14) (x := i 0) (y := i 1)
      law .remainder held left right).mpr valid

#print axioms goodQuot
#print axioms goodRem
end Makoto.S1.HostReserve.VC.Package.DivRem
