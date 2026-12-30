import DataRankedPhaseCompress

/-! Every plan using declared parameters has a finite representative,
    even when its levels are large or arbitrarily sparse. Check the
    correspondence through the scanner, including nested arguments,
    quantifiers, match arms and exceptions at a strict subexpression. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Synthesis

variable {p : Program} {u : Plan} {i n budget : Nat} {a : Nat → Nat}

theorem scans (u : Plan) (hi : i < p.specFns.length) :
    (∀ s e, visit p (compress p u) i s e = visit p u i s e) ∧
    (∀ r bs, scanBounds p (compress p u) i r bs = scanBounds p u i r bs) ∧
    (∀ r as, scanArms p (compress p u) i r as = scanArms p u i r as) ∧
    (∀ s es, scanArgs p (compress p u) i s es = scanArgs p u i s es) := by
  have key : (compress p u).key i = u.key i := by simp [compress,hi]
  have prior := priorEq u hi
  have step := descendsEq u hi
  apply visit.mutual_induct u i
  all_goals
    intros
    simp only [visit,scanBounds,scanArms,scanArgs, *]

theorem acceptsEq (u : Plan) (a : Nat → Nat) (hi : i < p.specFns.length) (n : Nat)
    (s : Facts) (e : Spec) :
    accepts p ⟨compress p u,a⟩ i n s e = accepts p ⟨u,a⟩ i n s e := by
  obtain ⟨body,_,_,args⟩ := scans u hi
  induction n generalizing s e with
  | zero => exact body s e
  | succ n ih =>
    have key : (compress p u).key i = u.key i := by simp [compress,hi]
    rw [accepts,accepts,body]
    unfold descend
    split <;> simp only [ih,key,args,forwardEq u a hi]

theorem compressed (p : Program) (u : Plan) (a : Nat → Nat) (n : Nat) :
    check p ⟨compress p u,a⟩ n = check p ⟨u,a⟩ n := by
  unfold check
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  rintro ⟨f,i⟩
  apply forall_congr'
  intro mem
  have hit : p.specFns[i]? = some f := List.mem_zipIdx_iff_getElem?.mp mem
  simp only [acceptsEq u a (List.getElem?_eq_some_iff.mp hit).choose]

theorem keyed (ok : Eligible p u) : Keyed p u := by
  intro i f slot
  have row := ok i
  rw [slot] at row
  exact row.2

theorem exhaustive (enough : count (grid p) ≤ budget) :
    (discover p n budget).isSome = true ↔ ∃ u a, Keyed p u ∧ check p ⟨u,a⟩ n = true := by
  rw [complete enough]
  constructor
  · rintro ⟨u,a,ok,pass⟩
    exact ⟨u,a,keyed ok,pass⟩
  rintro ⟨u,a,valid,pass⟩
  exact ⟨compress p u,a,compresses valid,(compressed p u a n).trans pass⟩

#print axioms scans
#print axioms acceptsEq
#print axioms compressed
#print axioms keyed
#print axioms exhaustive
end Synthesis
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
