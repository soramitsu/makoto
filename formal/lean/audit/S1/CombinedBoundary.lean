import CombinedTransfer

/-! A call's two transfers use the same actual arguments and the same
    returned state. Record every suspended box, its callee position, and
    the frames on each side of writeback. -/
namespace Makoto.S1.Linear.Combined
open Bridge Mutable
open Agreement (Agree landing)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {bs is : Live} {s t out : State} {v : Int} {l hold r : Makoto.S1.Frame}
    {c : OpenLoans.Site} {g : Fn} {dst : Option Nat}

theorem inRoute {args : List Owned.Actual} {k i : Nat} (m : (k,i) ∈ route bs args) :
    args[k]? = some ⟨.Value,.reg i⟩ ∧ i ∈ bs := by
  obtain ⟨⟨⟨mode,arg⟩,n⟩,atK,eq⟩ := List.mem_filterMap.mp m
  cases mode <;> cases arg <;> try contradiction
  rename_i i'
  change (if bs.contains i' then some (n,i') else none) = some (k,i) at eq
  split at eq <;> try contradiction
  cases eq
  exact ⟨List.mem_zipIdx_iff_getElem?.mp atK, List.contains_iff_mem.mp (by assumption)⟩

theorem removed {vs : List Value} (ok : Agree bs s l)
    (done : operands l (is.map Operand.move) = some (vs,hold)) :
    is.Nodup ∧
    (∀ i ∈ is, l i = some (boxed (Bridge.read s (.reg i))) ∧ hold i = none) ∧
    ∀ i ∉ is, hold i = l i := by
  induction is generalizing l vs with
  | nil => cases done; simp
  | cons i is ih =>
    simp only [List.map_cons,operands,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at done
    obtain ⟨⟨w,next⟩,first,⟨ws,u⟩,tail,eq⟩ := done
    cases eq
    obtain ⟨_,clear⟩ := Agreement.moved ok first
    obtain ⟨empty,apart⟩ := move_consumes first
    obtain ⟨uniq,hits,miss⟩ := ih clear tail
    have fresh : i ∉ is := by
      intro m
      have yes := (hits _ m).1
      rw [empty] at yes
      contradiction
    refine ⟨List.nodup_cons.mpr ⟨fresh,uniq⟩,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl | inTail
      · refine ⟨?_,(miss _ fresh).trans empty⟩
        cases hit : l j with
        | none => simp [operand,readSlot,hit] at first
        | some w =>
          obtain ⟨_,x,rfl,live⟩ := ok _ _ hit
          simp [Bridge.read,live]
      · have diff : j ≠ i := by rintro rfl; contradiction
        exact ⟨(apart _ diff).symm.trans (hits _ inTail).1,(hits _ inTail).2⟩
    · intro j off
      simp only [List.mem_cons,not_or] at off
      exact (miss _ off.2).trans (apart _ off.1)

theorem restored (ok : Agree bs s hold)
    (reply : OpenLoans.Returned c g s out v t)
    (sep : disjoint bs c.args = true)
    (place : landing bs c.dst (.send is dst) = true)
    (done : install hold dst (boxed v) = some r) : Agree bs t r := by
  obtain ⟨_,_,_,_,_,unchanged,written⟩ := reply
  have same : ∀ i w, hold i = some w → c.dst ≠ some i →
      i ∈ bs ∧ ∃ x, w = boxed x ∧ t i = some x := by
    intro i w hit diff
    obtain ⟨mem,x,eq,atI⟩ := ok _ _ hit
    refine ⟨mem,x,eq,(unchanged i diff ?_).trans atI⟩
    intro k edit
    have outside : i ∉ bs := by simpa using List.all_eq_true.mp sep (k,i) edit
    exact outside mem
  intro i w hit
  cases dst with
  | none =>
    cases done
    apply same i w hit
    intro eq
    have inside := (ok i w hit).1
    simp [landing,eq,inside] at place
  | some j =>
    simp only [landing,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at place
    rw [install] at done
    split at done <;> try contradiction
    cases done
    by_cases diff : i = j
    · subst i
      simp [setSlot] at hit
      exact ⟨place.2,v,hit.symm,written _ place.1⟩
    · exact same i w (by simpa [setSlot,diff] using hit) (by simp [place.1,Ne.symm diff])

#print axioms inRoute
#print axioms removed
#print axioms restored
end Makoto.S1.Linear.Combined
