import WindowsPausesTree

/-! Pending prefixes partition input streams. Replacing one node
    with its children preserves the number of matches, even when
    the oracle returns another byte after reporting EOF. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Word oracle Agree)
variable {A : Type} {run : Word → Option (Nat × A)} {fuel : Nat} {xs : List Word}
    {es : List (Word × A)}

theorem partition (ok : walk run fuel xs = some es) (i : Calls.Oracle) :
    (es.filter (fun e => fits i e.1)).length = (xs.filter (fits i)).length := by
  induction fuel generalizing xs es with
  | zero => cases xs <;> first | contradiction | simp_all [walk]
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [walk,Option.some.injEq] at ok
      rw [← ok]
      rfl
    | cons x xs =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
      obtain ⟨used,a,_,h⟩ := ok
      split at h
      · simp only [Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ys,more,rfl⟩ := h
        simp only [List.filter_cons]
        cases fits i x <;> simp [ih more]
      · rw [ih h,List.filter_append,List.length_append,oneBranch,List.filter_cons]
        cases fits i x <;> simp [Nat.add_comm]

theorem visited (ok : walk run fuel xs = some es) :
    es.length ≤ fuel ∧ ∀ e ∈ es, ∃ n, run e.1 = some (n,e.2) ∧ n ≤ e.1.length := by
  induction fuel generalizing xs es with
  | zero => cases xs <;> simp_all [walk]
  | succ n ih =>
    cases xs with
    | nil => simp_all [walk]
    | cons x xs =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
      obtain ⟨used,a,hit,h⟩ := ok
      split at h
      · rename_i bound
        simp only [Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ys,more,rfl⟩ := h
        obtain ⟨le,all⟩ := ih more
        rw [List.length_cons,List.forall_mem_cons]
        exact ⟨Nat.succ_le_succ le,⟨used,hit,bound⟩,all⟩
      · exact ⟨Nat.le_succ_of_le (ih h).1,(ih h).2⟩

theorem selected (ok : walk run fuel [[]] = some es) (i : Calls.Oracle) :
    ∃ e ∈ es, Agree e.1.length (oracle e.1) i ∧
      (∀ z ∈ es, Agree z.1.length (oracle z.1) i → z = e) ∧
      ∃ n, run e.1 = some (n,e.2) ∧ n ≤ e.1.length := by
  have len : (es.filter (fun e => fits i e.1)).length = 1 := (partition ok i).trans rfl
  obtain ⟨e,h⟩ := List.length_eq_one_iff.mp len
  have em := List.mem_filter.mp (h.symm ▸ List.mem_singleton_self e :
    e ∈ es.filter (fun z => fits i z.1))
  refine ⟨e,em.1,matchWord.mp em.2,?_,(visited ok).2 _ em.1⟩
  intro z mem agree
  have hz : z ∈ es.filter (fun t => fits i t.1) :=
    List.mem_filter.mpr ⟨mem,matchWord.mpr agree⟩
  exact List.mem_singleton.mp (h ▸ hz)

#print axioms partition
#print axioms visited
#print axioms selected
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
