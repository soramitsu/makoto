import LoanBatch

/-! Reading every written fragment again on the resulting frame. -/

namespace Makoto.S1.Loans.Regions

variable {s t out : Frame} {w : Patch} {ws : List Patch}

private theorem slice_eq {lo hi : Nat} {xs ys : List Value}
    (size : ys.length = hi-lo)
    (same : ∀ k, lo ≤ k → k < hi → xs[k]? = ys[k-lo]?) :
    (xs.drop lo).take (hi-lo) = ys := by
  apply List.ext_getElem?
  intro k
  by_cases hit : k < hi-lo
  · rw [List.getElem?_take,if_pos hit,List.getElem?_drop,
        same _ (by omega) (by omega),Nat.add_sub_cancel_left]
  · rw [List.getElem?_take,if_neg hit,List.getElem?_eq_none (by omega)]

theorem Applied.readback (done : Applied ws s t) (mem : w ∈ ws)
    (ready : Ready w s out) (live : w.part.result.allowed .read = true) :
    read t w.loan = out w.formal := by
  obtain ⟨⟨indices,value,size⟩,cap,xs,source,ord,bound⟩ := ready.again done.shape
  have result : ∀ k, w.part.lo ≤ k → k < w.part.hi →
      xs[k]? = w.part.contents[k-w.part.lo]? := by
    intro k lo hi
    exact (get_pack source).symm.trans (done.written w mem _ _ ⟨rfl,lo,hi⟩)
  rw [value]
  rcases w with ⟨r,f,p,coerce⟩
  change t r = some (pack cap xs) at source
  cases p with
  | element slot i v =>
    change index t slot = some i at indices
    change v.allowed .read = true at live
    have hit : xs[i]? = some v := by
      have atIndex := result i (Nat.le_refl _) (Nat.lt_succ_self _)
      simpa [Part.contents,Part.lo] using atIndex
    cases cap <;> simp [read,readView,Patch.loan,Part.projection,Part.result,view,
      source,pack,descend,indices,hit,View.child,guard,live]
  | window l h lo hi ys =>
    change index t l = some lo ∧ index t h = some hi at indices
    change allowedAll .read ys = true at live
    change ys.length = hi-lo at size
    change lo ≤ hi at ord
    change hi ≤ xs.length at bound
    have same := slice_eq (xs := xs) size result
    cases cap <;> cases coerce <;>
      simp [read,readView,Patch.loan,Part.projection,Part.result,view,source,pack,descend,
        indices.1,indices.2,window,guard,ord,bound,same,Value.allowed,live,size,Value.elems]

theorem Recorded.readback {ls : List Loan} {seed entry : Frame}
    (record : Recorded ls ws s out) (ok : snapshot s seed ls = some entry)
    (live : ∀ w ∈ ws, w.part.result.allowed .read = true) :
    ∃ t, Applied ws s t ∧ (∀ gs, ls.Perm gs → restore out gs s = some t) ∧
      ∀ w ∈ ws, read t w.loan = out w.formal := by
  obtain ⟨t,done,restore⟩ := record.restore_any ok
  exact ⟨t,done,restore,fun x mem =>
    done.readback mem ((record.checked ok).1 x mem) (live x mem)⟩

end Makoto.S1.Loans.Regions
