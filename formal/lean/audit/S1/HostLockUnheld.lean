import HostLockGrounded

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
variable {fid depth : Nat} {bs : List UInt8}

theorem outerReturn (base : baseLock cfg = false)
    (ret : (event cur p b s a cfg).status = .returned) :
    cfg.saved = [] ∧ cfg.live.unlock = false ∧ pending cfg = 0 := by
  have small := baseStep cur p b (advise s a (command cur p cfg)) {cfg with ticks := s.spent}
  have empty : cfg.saved = [] := small.2 ret
  simp only [baseLock,empty,outer] at base
  exact ⟨empty,base,by simp [pending,empty,base]⟩

theorem unheld [DecidableEq V] (ok : check bs depth fid = some p) (seed : Seed) (ys : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) ys = x)
    (live : x.pool.stop = .live) (found : x.stack x.pool.current.id = some cfg)
    (ret : (event cur p b x.pool a cfg).status = .returned) :
    cfg.saved = [] ∧ cfg.live.unlock = false ∧ x.pool.locks = [] ∧
    ∀ i, x.pool.cells i ≠ some none := by
  subst x
  have base := grounded fid seed ys _ _ found
  obtain ⟨empty,plain,zero⟩ := outerReturn base ret
  obtain ⟨good,_,count⟩ := fullStack ok seed ys live
  have exactDepth := count _ _ found
  rw [credit,if_pos rfl,zero] at exactDepth
  have clear := List.length_eq_zero_iff.mp exactDepth.symm
  refine ⟨empty,plain,clear,?_⟩
  intro i busy
  have mem := (good.held i).mp busy
  simp [clear] at mem

theorem recordedCells (s : Pool V) (w : Option V) :
    (record s w).locks = s.locks ∧ (record s w).cells = s.cells := by
  cases w <;> exact ⟨rfl,rfl⟩

theorem scheduledCells (c : Codes V) (s : Pool V) :
    (schedule c s).locks = s.locks ∧ (schedule c s).cells = s.cells := by
  unfold schedule
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  rw [(recordedCells _ _).1,(recordedCells _ _).2]
  exact ⟨rfl,rfl⟩

theorem finishedCells (c : Codes V) (s : Pool V) (v : V) :
    (finish c s v).locks = s.locks ∧ (finish c s v).cells = s.cells := by
  unfold finish
  split
  · exact ⟨rfl,rfl⟩
  · rw [(scheduledCells c _).1,(scheduledCells c _).2]
    (repeat' split) <;> exact ⟨rfl,rfl⟩

#print axioms outerReturn
#print axioms unheld
#print axioms recordedCells
#print axioms scheduledCells
#print axioms finishedCells
end Makoto.S1.Cooperative.Network.Registry.LockStack
