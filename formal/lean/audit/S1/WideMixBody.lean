import WideMixDecode
import WideMixBorrow
import ChainHelper

/-! Execute each statement in the decoded helper, including the
unbox before the first store and every subsequent copy. -/
namespace Makoto.S1.WideMix
open Forest (Roots State)
open Chain (mark runBody)
open Loans

variable {n k i : Nat} {xs : Roots} {s : Frame} {v : Value} {x : Int}
  {code : List Schema.Stmt} {p : Schema.Program} {q : Shape}

structure Views (n : Nat) (xs : Roots) : Prop where
  live : ∀ j < n, allowedAll .read (xs j) = true
  size : ∀ j < n, 0 < (xs j).length

theorem copies_ok {js : List Nat} (parsed : copies n js code = true)
    (lt : ∀ j ∈ js, j < n) (uniq : js.Nodup) (views : Views n xs)
    (slots : ∀ j ∈ js, s j = some (.array (xs j))) (value : s (n+2) = some v)
    (copy : v.allowed .copy = true) :
    ∃ t, runBody 5 code s = some t ∧
      (∀ j ∈ js, t j = some (.array ((xs j).set 0 v))) ∧
      ∀ j ≤ n, j ∉ js → t j = s j := by
  induction js generalizing code s with
  | nil =>
    unfold copies at parsed
    split at parsed
    · exact ⟨s,rfl,by simp,fun _ _ _ => rfl⟩
    contradiction
  | cons j js ih =>
    unfold copies at parsed
    split at parsed
    · rename_i dst a site _ b idx y last _ tail
      simp only [Bool.and_eq_true,beq_iff_eq] at parsed
      obtain ⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,next⟩ := parsed
      subst dst a site b idx y last
      have bound : j < n := lt j List.mem_cons_self
      let t := mark s (n+3+j)
      let u := setSlot t j (some (.array ((xs j).set 0 v)))
      have seen : s j = some (.array (xs j)) := slots j List.mem_cons_self
      have check := Chain.bounds_zero (n := n+3+j) (2*j+1) seen (views.live _ bound) (views.size _ bound)
      have store := Chain.store (s := t) (i := j) (n := n+3+j) (j := n+2) (2*j+1+1)
        ((slot_frame _ _ (by omega)).trans seen) (Chain.mark_index _ _) (views.size _ bound)
        ((slot_frame _ _ (by omega)).trans value) copy
      have off (r : Nat) (small : r ≤ n+2) (ne : r ≠ j) : u r = s r :=
        (slot_frame _ _ ne).trans (slot_frame _ _ (by omega))
      obtain ⟨miss,distinct⟩ := List.nodup_cons.mp uniq
      have less (r : Nat) (mem : r ∈ js) := lt r (List.mem_cons_of_mem _ mem)
      obtain ⟨out,run,done,same⟩ := ih next less distinct
        (s := u) (fun r mem => (off _ (by have := less r mem; omega)
          (fun eq => miss (eq ▸ mem))).trans (slots _ (List.mem_cons_of_mem _ mem)))
        ((off _ (Nat.le_refl _) (by omega)).trans value)
      refine ⟨out,?_,?_,?_⟩
      · dsimp only [t] at store
        simp only [runBody,Mixed.place,Mixed.project,List.map,check,store,Except.toOption,Bind.bind,Option.bind]
        exact run
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | h
        · rw [same _ (by omega) miss]
          exact if_pos rfl
        exact done _ h
      intro r hr hm
      obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr hm)
      exact (same _ hr absent).trans (off _ (by omega) ne)
    contradiction

end Makoto.S1.WideMix
