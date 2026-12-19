import DynamicPairs

/-! Binding succeeds for any well-separated list of readable loans.
Parameter slots already bound by value survive if they are distinct from
the loan formals. For windows, validation uses the caller's checked slots. -/
namespace Makoto.S1.Loans

variable {s seed : Frame} {ls : List Loan}

private theorem bind_head {g : Loan} {v : Value} {t : Frame} {rest : Option Frame}
    (first : read s g = some v) (tail : rest = some t) :
    (do let x ← read s g
        let u ← rest
        return setSlot u g.formal (some x)) = some (setSlot t g.formal (some v)) := by
  rw [first,tail]
  rfl

theorem snapshot_bindings (distinct : (ls.map Loan.formal).Nodup)
    (ok : pairs s ls = true) (safe : stable ls = true)
    (ready : ∀ g ∈ ls, ∃ v, read s g = some v) :
    ∃ t, snapshot s seed ls = some t ∧
      (∀ g ∈ ls, ∃ v, read s g = some v ∧ t g.formal = some v) ∧
      ∀ i, i ∉ ls.map Loan.formal → t i = seed i := by
  suffices ∃ t, snapshot s seed ls = some t ∧
      ∀ i, i ∉ ls.map Loan.formal → t i = seed i by
    obtain ⟨t,done,untouched⟩ := this
    exact ⟨t,done,(snapshot_reads done).2.2,untouched⟩
  rw [snapshot,if_pos ⟨distinct,ok,safe⟩]
  clear distinct ok safe
  induction ls with
  | nil => exact ⟨seed,rfl,fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨v,first⟩ := ready g List.mem_cons_self
    obtain ⟨t,tail,untouched⟩ := ih (fun h mem => ready h (List.mem_cons_of_mem _ mem))
    refine ⟨_,bind_head first tail,?_⟩
    intro i off
    simp only [List.map_cons,List.mem_cons,not_or] at off
    exact (slot_frame _ _ off.1).trans (untouched i off.2)

end Makoto.S1.Loans
