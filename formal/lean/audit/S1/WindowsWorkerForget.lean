import WindowsWorkerApart

/-! Erasing a previously issued worker leaves a legal registry history.
    Its projected actions retain the prohibition on self-join. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Split
set_option autoImplicit false

theorem forget {V : Type} {s t : Registry V} {k : Nat} {xs : List (Change V)}
    (old : k < s.next) (path : Interleaving s xs t) :
    Interleaving (s.put k none) (xs.flatMap (apart k)) (t.put k none) ∧
      (∀ a e, (a,e) ∈ xs.flatMap (actions k) → a ≠ .reserve k) := by
  induction path with
  | nil => exact ⟨.nil _,by simp⟩
  | @cons s m t c xs move _ ih =>
    have after : k < m.next := by
      cases move
      · exact old
      · exact Nat.lt_succ_of_lt old
      · exact Nat.lt_succ_of_lt old
      · exact old
    obtain ⟨rest,safe⟩ := ih after
    cases move with
    | fail => exact ⟨.cons .fail rest,safe⟩
    | skip room => exact ⟨.cons (.skip room) rest,safe⟩
    | spawn i room =>
      rw [commute old] at rest
      exact ⟨.cons (.spawn i room) rest,safe⟩
    | @update i a v e worker other go =>
      by_cases eq : i = k
      · subst i
        rw [overwrite] at rest
        refine ⟨by simpa [apart] using rest,?_⟩
        intro b f used
        simp only [List.flatMap_cons,actions,if_true,List.singleton_append,List.mem_cons,
          Prod.mk.injEq] at used
        rcases used with ⟨rfl,rfl⟩ | tail
        · exact other
        · exact safe b f tail
      · rw [exchange s eq] at rest
        have valid : step ((s.put k none).read i) a = some (v,e) := by
          simpa [Tasks.Table.put,eq] using go
        refine ⟨?_,by simpa [actions,Ne.symm eq] using safe⟩
        simpa [apart,eq] using Interleaving.cons (.update worker other valid) rest

#print axioms forget
end Makoto.S1.Cooperative.Lifecycle.Windows.Split
