import HostLockFrames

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

theorem fetched (a : Raw.Advice) (k : Raw.Spine C) (result : Option (Stmt × C)) :
    Depth (pending cfg)
      ((result.map fun pair => decode p pair.1).getD .ordinary)
      (Raw.fetch cur p b a cfg k result) := by
  cases result with
  | none => simp [Raw.fetch,Depth,Raw.moving,pending,Raw.Config.set,List.countP_cons]
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    simp only [Raw.fetch,Option.map_some,Option.getD_some]
    split
    · simp [Depth,pending,List.countP_cons]
    · split
      · exact True.intro
      · exact rawAction _ (plannedCall _ _ _)

theorem dispatchDepth (a : Raw.Advice) (k : Raw.Spine C) :
    let action := match k with
      | .block code :: _ => ((cur.fetch code).map fun pair => decode p pair.1).getD .ordinary
      | _ => Op.ordinary
    Depth (pending cfg) action (Raw.dispatch cur p b a cfg k) := by
  cases k with
  | nil => exact True.intro
  | cons hd tail =>
    cases hd with
    | block code => exact fetched _ _ _
    | loop loop phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> simp [Depth,pending,Raw.moving,Raw.Config.set,Raw.stop,List.countP_cons]

theorem tickDepth (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (s : Pool V) (a : Answer V) (q : Raw.Config C) :
    Depth (pending q) (command cur p q) (event cur p b s a q) :=
  dispatchDepth (cfg := {q with ticks := s.spent}) _ _

theorem startsEmpty {fid : Nat} (start : Raw.beginAt cur p fid = some cfg) : pending cfg = 0 := by
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at start
  obtain ⟨_,_,_,_,rfl⟩ := start
  simp [pending,Raw.start]

#print axioms fetched
#print axioms dispatchDepth
#print axioms tickDepth
#print axioms startsEmpty
end Makoto.S1.Cooperative.Network.Registry.LockStack
