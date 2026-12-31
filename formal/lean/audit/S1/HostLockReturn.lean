import HostLockUnheld
import HostRegistryFuelTransit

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

/-- A task's outer return retires just its stack. There is no busy
    cell to reclaim on this path, even when the scheduler cannot
    select another task. Faults inside a callback are separate. -/
theorem retires (ok : check bs depth fid = some p) (seed : Seed) (ys : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) ys = x)
    (live : x.pool.stop = .live) (found : x.stack x.pool.current.id = some cfg)
    (ret : (event cur p b x.pool a cfg).status = .returned) :
    let z := tick cur p b c x a
    x.pool.locks = [] ∧ z.pool.locks = [] ∧
    z.pool.cells = x.pool.cells ∧ (∀ i, z.pool.cells i ≠ some none) ∧
    z.pool.stop ≠ .invalid ∧ z.stack x.pool.current.id = none ∧
    (∀ i, i ≠ x.pool.current.id → z.stack i = x.stack i) := by
  obtain ⟨_,_,clear,free⟩ := unheld ok seed ys arrived live found ret
  let r := event cur p b x.pool a cfg
  let s := {x.pool with spent := r.state.ticks}
  let out := finish c s a.value
  have eq : tick cur p b c x a =
      (⟨out,stacks cur p x (command cur p cfg) out r⟩ : System C V) := by
    have done : r.status = .returned := ret
    change tick cur p b c x a = _
    rw [show tick cur p b c x a = commit cur p c x a (command cur p cfg) r by
      simp only [tick,live,found,r,event]]
    simp only [commit,done,transit]
    rfl
  have no : out.stop ≠ .invalid := fun bad =>
    ((workerInvalid (c := c) (s := s) live a.value).mp bad).2 clear
  have same : out.cells = x.pool.cells := (finishedCells c s a.value).2
  have locks : out.locks = [] := (finishedCells c s a.value).1.trans clear
  have next : out.next = x.pool.next := by
    rcases Fuel.transitNext c s a .ordinary .returned .ret with atId | ⟨_,_,bad⟩
    · exact atId
    · contradiction
  change r.status = .returned at ret
  dsimp only
  rw [eq]
  refine ⟨clear,locks,same,?_,no,?_,?_⟩
  · intro i
    exact (show out.cells i ≠ some none by rw [same]; exact free _)
  · simp [stacks,ret]
  · intro i other
    cases command cur p cfg <;> simp [stacks,other,next]

#print axioms retires
end Makoto.S1.Cooperative.Network.Registry.LockStack
