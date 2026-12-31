import HostLockCovered

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

open Simulation
variable [DecidableEq V] {fid depth : Nat} {bs : List UInt8}

theorem coveredRun (good : Closed p) (start : Tracked cur p x)
    (initially : Covered x) (xs : List (Answer V))
    (live : (run cur p b c x xs).pool.stop = .live) :
    Covered (run cur p b c x xs) := by
  induction xs generalizing x with
  | nil => exact initially
  | cons a xs ih =>
    have current : x.pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have active : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    exact ih (tracking good start a).2 (coveringTick initially start current active) live

theorem fullStack (ok : check bs depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let y := run cur p b c (initial cur p fid seed) xs
    Good y.pool ∧
    (∃ q, y.stack y.pool.current.id = some q ∧ pending q = y.pool.locks.length) ∧
    (∀ i q, y.stack i = some q → pending q = credit y.pool i) := by
  intro y
  obtain ⟨_,good,_⟩ := accepted ok
  have bound : Fits y := frames seed xs live
  have exactDepth : Covered y :=
    coveredRun good (trackedStart good fid seed) (fun _ _ => Nat.zero_le _) xs live
  have size (i : Nat) (q : Raw.Config C) (h : y.stack i = some q) :
      pending q = credit y.pool i := by
    apply Nat.le_antisymm (bound _ _ h)
    by_cases eq : i = y.pool.current.id
    · subst i
      rw [credit,if_pos rfl]
      exact exactDepth q h
    · rw [credit,if_neg eq]
      exact Nat.zero_le _
  obtain ⟨q,hit⟩ := current (ready ok seed xs live).1
  refine ⟨invariant seed fid xs,⟨q,hit,?_⟩,size⟩
  exact (size _ _ hit).trans (if_pos rfl)

#print axioms coveredRun
#print axioms fullStack
end Makoto.S1.Cooperative.Network.Registry.LockStack
