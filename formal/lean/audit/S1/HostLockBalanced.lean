import HostLockDelta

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

theorem checkedFetch (a : Raw.Advice) (k : Raw.Spine C) (pc : C)
    (ok : Clear p (cur.rest pc)) :
    Balanced (pending cfg)
      (((cur.fetch pc).map fun pair => decode p pair.1).getD .ordinary)
      (Raw.fetch cur p b a cfg k (cur.fetch pc)) := by
  cases found : cur.fetch pc with
  | none => simp [Raw.fetch,Balanced,Raw.moving,pending,Raw.Config.set,List.countP_cons,increase]
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    have h := cur.current pc
    rw [found] at h
    have shape : cur.rest pc = stmt :: cur.rest next := by
      cases eq : cur.rest pc <;> simp [eq,Raw.uncons] at h <;> simp [h.1,h.2]
    rw [shape] at ok
    simp only [Raw.fetch,Option.map_some,Option.getD_some]
    split
    · simp [Balanced]
    · split
      · simp [Balanced,Raw.stop]
      · exact exactAction _ (declaredCall ok _)

theorem balancedStep (ok : Control cur p cfg) (a : Raw.Advice) :
    Balanced (pending cfg) (command cur p cfg) (Raw.step cur p b a cfg) := by
  have stack := ok.1
  unfold Raw.step command
  cases shape : cfg.live.stack with
  | nil => simp [Raw.dispatch,Raw.stop,Balanced]
  | cons head tail =>
    rw [shape] at stack
    have checked := (push.mp stack).1
    cases head with
    | block pc => exact checkedFetch _ _ _ checked
    | loop loop phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;>
          simp [Balanced,pending,Raw.moving,Raw.Config.set,Raw.stop,List.countP_cons,increase]

theorem exactTick (ok : Control cur p cfg) (b : Raw.Budget) (s : Pool V) (a : Answer V) :
    Balanced (pending cfg) (command cur p cfg) (event cur p b s a cfg) :=
  balancedStep (cfg := {cfg with ticks := s.spent}) ok _

#print axioms checkedFetch
#print axioms balancedStep
#print axioms exactTick
end Makoto.S1.Cooperative.Network.Registry.LockStack
