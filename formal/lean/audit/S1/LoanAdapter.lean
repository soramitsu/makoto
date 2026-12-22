import LoanReadback
import MixedAdapter

/-!
The ordinary call adapter checks and consumes by-value arguments before
the snapshot. At return, arbitrary permutations of the loans agree on
the complete resulting frame, including the optional destination.
-/

namespace Makoto.S1.Loans.Regions

variable {s saved entry out : Frame} {p : Mixed.Plan} {ws : List Patch}

theorem Recorded.returned (record : Recorded p.loans ws saved out)
    (live : ∀ w ∈ ws, w.part.result.allowed .read = true) : Mixed.returned p out = true := by
  apply List.all_eq_true.mpr
  intro l mem
  cases ex : l.exclusive with
  | false => simp
  | true =>
    have chosen : l ∈ p.loans.filter Loan.exclusive := List.mem_filter.mpr ⟨mem,ex⟩
    rw [record.bindings] at chosen
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp chosen
    have visible := live w h
    have reply := (record.replies w h).2.1
    simp [Patch.loan,readSlot,guard,visible,reply]

theorem Recorded.finish (record : Recorded p.loans ws saved out)
    (prepared : Mixed.prepare s p = some (saved,entry))
    (live : ∀ w ∈ ws, w.part.result.allowed .read = true) (v : Value) :
    ∃ t, Applied ws saved t ∧ (∀ w ∈ ws, read t w.loan = out w.formal) ∧
      ∀ gs, p.loans.Perm gs → Mixed.finish {p with loans := gs} saved out v =
          some (Mixed.result p t v) := by
  obtain ⟨_,_,seed,snap⟩ := Mixed.prepared prepared
  obtain ⟨t,done,orders,again⟩ := record.readback snap live
  refine ⟨t,done,again,?_⟩
  intro gs perm
  have ready := record.returned live
  have permuted : Mixed.returned {p with loans := gs} out = true := by
    apply List.all_eq_true.mpr
    intro l mem
    exact List.all_eq_true.mp ready l (perm.mem_iff.mpr mem)
  rw [Mixed.finish,permuted]
  simp [guard,orders gs perm,Mixed.result]

end Makoto.S1.Loans.Regions
