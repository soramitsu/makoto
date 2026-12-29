import HostLedgerSum
import HostDeclarationRecipes

/-! Check the sum definition and the full recursive sum-update lemma.
    The two prefix equalities use the actual indexed list update, and the
    closing application uses the decoded sum interpretation on both sides. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger.Decl
open Schema Raw Full Raw.Full.Goal ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000

private abbrev Evidence := DeclarationRows.Recipe recognized
private def slice0 : Term := .var (.free 0 (.Slice (.Int .U64)))
private def xs : Term := .var (.free 0 (.Seq (.Int .U64)))
private def i : Term := .var (.free 1 .MathInt)
private def z : Term := .var (.free 2 (.Int .U64))
private def ys : Term := .var (.free 3 (.Seq (.Int .U64)))
private def lastOf (s : Term) : Term := .bin .sub (.len s) (.int 1)
private def cut (s : Term) : Term := .part s (.int 0) (lastOf xs)
private def writeAt (s : Term) : Term := .set false s i z
private def idx (s k : Term) : Term :=
  .bin .and (.bin .le (.int 0) k) (.bin .lt k (.len s))
private def canCut (s t : Term) : Term :=
  .bin .and (.bin .le (.int 0) (.int 0)) (.bin .and (.bin .le (.int 0) (lastOf s))
    (.bin .le (lastOf s) (.len t)))
private def shorter (s t : Term) : Term :=
  .bin .and (.bin .le (.int 0) (.len s)) (.bin .lt (.len t) (.len s))
private def nonempty : Term := .not (.bin .eq (.len slice0) (.int 0))
private def valid : Term := idx xs i
private def bound : Term := .bin .eq ys (cut xs)
private def atEnd : Term := .bin .eq i (lastOf xs)
private def total (s : Term) : Term := .app 0 (.cons s .nil)

private theorem intEq {a b : Int} : Image.int a = Image.int b ↔ a = b :=
  ⟨fun h => congrArg Image.num h, fun h => by rw [h]⟩

private theorem replaced (xs : List Image) (i : Int) (x : Image) :
    (replace xs i x).length = xs.length := by
  unfold replace
  split <;> simp

attribute [local simp] slice0 xs i z ys lastOf cut writeAt idx canCut shorter nonempty
  valid bound atEnd total intEq replaced numeric slice Term.valApp

def recipes : List Evidence := [
  ⟨false,[nonempty],canCut slice0 slice0,by
    intro _ p ρ _ _ _ h
    simp at *
    have size := List.length_pos_iff.mpr h
    omega⟩,
  ⟨false,[nonempty],idx slice0 (lastOf slice0),by
    intro _ p ρ _ _ _ h
    simp at *
    have size := List.length_pos_iff.mpr h
    omega⟩,
  ⟨false,[nonempty],shorter slice0 (.part slice0 (.int 0) (lastOf slice0)),by
    intro _ p ρ _ _ _ h
    simp at *
    have size := List.length_pos_iff.mpr h
    omega⟩,
  ⟨false,[valid],valid,by
    intro _ p ρ _ _ _ h
    exact (givenCons.mp h).1⟩,
  ⟨false,[valid],canCut xs xs,by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨false,[valid],canCut xs (writeAt xs),by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨false,[valid,bound,atEnd],.bin .eq (cut (writeAt xs)) ys,by
    intro _ p ρ _ _ _ h
    simp only [givenCons,givenNil,and_true] at h
    obtain ⟨lo,pre,last⟩ := h
    simp at *
    rw [pre,replace,if_pos lo.1]
    rw [List.take_set_of_le]
    simp [last]⟩,
  ⟨true,[valid,bound,.not atEnd],idx ys i,by
    intro _ p ρ _ _ atI h
    obtain ⟨n,eq⟩ := atI rfl
    simp only [givenCons,givenNil,and_true] at h
    obtain ⟨lo,pre,ne⟩ := h
    simp [eq] at *
    rw [pre]
    simp
    omega⟩,
  ⟨false,[valid,bound],shorter xs ys,by
    intro _ p ρ _ _ _ h
    simp only [givenCons,givenNil,and_true] at h
    obtain ⟨lo,pre⟩ := h
    simp at *
    rw [pre]
    simp
    omega⟩,
  ⟨false,[valid,bound],.bin .eq (cut (writeAt xs)) (writeAt ys),by
    intro _ p ρ _ _ _ h
    simp only [givenCons,givenNil,and_true] at h
    obtain ⟨lo,pre⟩ := h
    simp at *
    simp [pre,replace,lo.1,List.take_set]⟩,
  ⟨false,[valid],.bin .eq (total (writeAt xs))
    (.bin .add (.bin .sub (total xs) (.get (.Int .U64) xs i)) z),by
    intro _ p ρ eqs seen _ h
    simp at *
    rw [sumAt eqs seen,sumAt eqs seen]
    simp only [replace,nth,Image.childrenNode,Image.numInt,if_pos h.1,intEq]
    exact replaceTotal _ _ (show
      (ρ (.free 1 .MathInt)).num.toNat <
        (ρ (.free 0 (.Seq (.Int .U64)))).children.length by omega)⟩]

end Makoto.S1.HostReserve.VC.Package.Ledger.Decl
