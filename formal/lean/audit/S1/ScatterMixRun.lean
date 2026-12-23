import ScatterMixRestore

/-! Run the common decoded helper on the complete snapshot. The post-call
frame accounts for each store and removes the moved caller box. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State)
open WideMix (stored)
variable {n dst i : Nat} {root k stop : Nat → Nat} {sizes : List Nat}
    {s : Frame} {a : Roots} {p : Schema.Program} {x : Int} {v : Value}


private theorem distinct_list (js : List Nat) (unique : js.Nodup) :
    effect id k x v js a i =
      if i ≠ 0 ∧ i ∈ js then (a i).set (k i) (stored x v i) else a i := by
  induction js generalizing a with
  | nil => simp [effect]
  | cons j js ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp unique
    rw [effect,ih tail]
    by_cases same : i = j
    · subst i
      simp [update,miss]
    simp [update,same]

theorem distinct_effect (lt : i < n) :
    effect id k x v (List.range n) a i =
      if i = 0 then a i else (a i).set (k i) (stored x v i) := by
  rw [distinct_list _ List.nodup_range]
  simp [lt,ite_not]

theorem Layout.views_ok (ok : Layout n root dst k stop sizes) (base : State sizes s a) :
    WideMix.Views n (views root k stop a) := by
  refine ⟨fun j lt => Chain.part_live ((base.typed _ (ok.bound j lt)).live .read),?_⟩
  intro j lt
  obtain ⟨lo,hi⟩ := ok.room _ lt
  exact Chain.part_size lo (by rw [base.len _ (ok.bound j lt)]; exact hi)

theorem Layout.donor_ok (ok : Layout n root dst k stop sizes) (base : State sizes s a) :
    (views root k stop a 0)[0]? = some (donor root k a) ∧
    (a (root 0))[k 0]? = some (donor root k a) ∧
    ∃ u, donor root k a = .num .u8 u ∧ Ty.u8.Fits u := by
  have lt : 0 < n := Nat.lt_of_lt_of_le (by decide) ok.arity
  have bound := ok.bound 0 lt
  obtain ⟨l,h⟩ := ok.room 0 lt
  rw [← base.len _ bound] at h
  have valid : k 0 < (a (root 0)).length := by omega
  simp only [donor,List.getElem?_eq_getElem valid,Option.getD_some]
  exact ⟨Chain.part_first l h,trivial,base.typed _ bound _ (List.getElem_mem valid)⟩

theorem invoke_ok (parsed : WideMix.helperBody n ((p.fns[5]?).bind (·.body)) = true)
    (ok : Layout n root dst k stop sizes)
    (base : State sizes s a) (ends : CheckedAt dst s k stop n)
    (box : s (dst+1) = some (.box (.num .u8 x))) (small : Ty.u8.Fits x) :
    ∃ t, WideMix.invoke p (plan n root dst) s = some t ∧
      State sizes t (effect root k x (donor root k a) (List.range n) a) ∧
      ∀ j ≥ sizes.length, t j = if j = dst+1 then none else s j := by
  obtain ⟨e,init,slots,value⟩ := prepare_ok ok base ends box
  obtain ⟨hit,_,y,fromRoot,byte⟩ := ok.donor_ok base
  have copy : (donor root k a).allowed .copy = true := by rw [fromRoot]; rfl
  obtain ⟨out,ran,_,_,results⟩ :=
    WideMix.run_put parsed ok.arity (ok.views_ok base) slots value hit copy
  have typed (j : Nat) : ∃ u, stored x (donor root k a) j = .num .u8 u ∧ Ty.u8.Fits u := by
    unfold stored
    split
    · exact ⟨_,rfl,small⟩
    exact ⟨y,fromRoot,byte⟩
  obtain ⟨t,finished,roots,off⟩ :=
    finish_ok ok (ok.saved_state base) ends.saved (out := out)
      (fun j h => results j (List.mem_range.mp h)) typed
  refine ⟨t,?_,roots,?_⟩
  · unfold WideMix.invoke
    rw [init]
    change (Chain.runAt p 5 e).bind _ = _
    rw [ran]
    exact finished
  intro j h
  simp only [off j h,saved,eq_comm (a := dst+1)]

theorem checked_slot (ends : CheckedAt dst s k stop n) (lo : dst+2 ≤ i) (hi : i < slots dst n) :
    ∃ v : Scalar, s i = some (.scalar v) := by
  let j := (i-(dst+2))/2
  unfold slots at hi
  have step := ends j (by unfold j; omega)
  have idx : ∃ u, index s i = some u := by
    have cases : i = slots dst j ∨ i = slots dst j+1 := by unfold slots j; omega
    rcases cases with eq | eq
    · exact ⟨_,eq.symm ▸ step.1⟩
    exact ⟨_,eq.symm ▸ step.2⟩
  obtain ⟨_,idx⟩ := idx
  unfold index at idx
  split at idx
  · exact ⟨_,by assumption⟩
  contradiction

end Makoto.S1.ScatterMix
