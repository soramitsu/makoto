import HostLockCredit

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

theorem tickFits (good : Good x.pool) (fits : Fits x)
    (live : (tick cur p b c x a).pool.stop = .live) : Fits (tick cur p b c x a) := by
  cases active : x.pool.stop with
  | live =>
    cases hit : x.stack x.pool.current.id with
    | none => simp [tick,active,hit,invalid] at live
    | some q =>
      have eq : tick cur p b c x a =
          commit cur p c x a (command cur p q) (event cur p b x.pool a q) := by
        simp only [tick,active,hit,event]
      rw [eq] at live ⊢
      exact commitFits good active fits hit (tickDepth _ _ _ _ _ _) live
  | _ => simp only [tick,active]; exact fits

theorem runFits (good : Good x.pool) (fits : Fits x) (xs : List (Answer V))
    (live : (run cur p b c x xs).pool.stop = .live) : Fits (run cur p b c x xs) := by
  induction xs generalizing x with
  | nil => exact fits
  | cons a xs ih =>
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have active : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    exact ih (preserve good a) (tickFits good fits active) live

theorem frames (seed : Seed) (answers : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) answers).pool.stop = .live) :
    Fits (run cur p b c (initial cur p fid seed) answers) :=
  runFits (invariant (b := b) (c := c) seed fid []) (freshFits cur p fid seed) answers live

#print axioms tickFits
#print axioms runFits
#print axioms frames
end Makoto.S1.Cooperative.Network.Registry.LockStack
