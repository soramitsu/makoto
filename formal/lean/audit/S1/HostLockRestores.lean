import HostLockHeld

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
variable [DecidableEq V] {fid : Nat}

/-- A switching return finds a held cell and restores its payload.
    Scheduling can still reject a nested return with another lock. -/
theorem restores (seed : Seed) (answers : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) answers = x)
    (live : x.pool.stop = .live) (found : x.stack x.pool.current.id = some cfg)
    (changed : (event cur p b x.pool a cfg).status = .switched)
    (ret : (event cur p b x.pool a cfg).mark = .ret) :
    ∃ i tail h, x.pool.locks = i::tail ∧ x.pool.cells i = some none ∧
      Cells.unlock x.pool.cells i a.value = some h ∧
      Inv h tail x.pool.newCell ∧ h i = some (some a.value) ∧
      ((tick cur p b c x a).pool.stop = .invalid ↔ tail ≠ []) := by
  have stack : Fits x := by
    rw [← arrived] at live ⊢
    exact frames seed answers live
  have bounded := stack _ _ found
  rw [credit,if_pos rfl] at bounded
  have count := tickDepth cur p b x.pool a cfg
  simp [Depth,changed,ret] at count
  have good : Good x.pool := by
    rw [← arrived]
    exact invariant seed fid answers
  let s := {x.pool with spent := (event cur p b x.pool a cfg).state.ticks}
  have test : (tick cur p b c x a).pool.stop = .invalid ↔ x.pool.locks.length ≠ 1 := by
    have eq : tick cur p b c x a = commit cur p c x a (command cur p cfg) (event cur p b x.pool a cfg) := by
      simp only [tick,live,found,event]
    rw [eq]
    simp only [commit,changed,ret]
    exact unlockInvalid (c := c) (s := s) good live a.value
  cases locks : x.pool.locks with
  | nil => rw [locks,List.length_nil] at bounded; omega
  | cons i tail =>
    unfold Good at good
    rw [locks] at good
    have busy := (good.held i).mpr (by simp)
    obtain ⟨h,write,ok⟩ := release good a.value
    refine ⟨i,tail,h,rfl,busy,write,ok,?_,?_⟩
    · simp [Cells.unlock,busy] at write
      rw [← write]
      simp [Cells.write]
    · simp [test,locks]

#print axioms restores
end Makoto.S1.Cooperative.Network.Registry.LockStack
