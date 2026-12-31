import HostLockTotal

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

/-- The oldest frame starts with its unlock flag clear. The same
    function may also be called as a lock callback in another frame. -/
def outer : Bool → List (Raw.Frame C) → Bool
  | u, [] => u
  | _, f::fs => outer f.unlock fs

def baseLock (q : Raw.Config C) := outer q.live.unlock q.saved

def KeepsBase (q : Raw.Config C) (event : Raw.Event C) :=
  baseLock event.state = baseLock q ∧ (event.status = .returned → q.saved = [])

theorem baseAction (cur : Raw.Cursor C) (b : Raw.Budget) (q : Raw.Config C) (op : Raw.Op) :
    KeepsBase q (Raw.act cur b q op) := by
  cases op with
  | ret => cases h : q.saved <;> cases k : q.live.unlock <;>
      simp [Raw.act,h,k,KeepsBase,baseLock,outer]
  | jump | call =>
    simp only [Raw.act]
    split <;> simp [KeepsBase,Raw.moving,Raw.Config.set,baseLock,outer]
  | _ => simp [Raw.act,Raw.moving,Raw.stop,Raw.Config.set,KeepsBase,baseLock]

theorem baseStep (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (input : Raw.Advice) (q : Raw.Config C) :
    KeepsBase q (Raw.step cur p b input q) := by
  unfold Raw.step
  cases q.live.stack with
  | nil => simp [Raw.dispatch,Raw.stop,KeepsBase]
  | cons x tail =>
    cases x with
    | loop l phase =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;>
        simp [Raw.moving,Raw.stop,Raw.Config.set,KeepsBase,baseLock]
    | block code =>
      simp only [Raw.dispatch,Raw.fetch]
      split
      · simp [Raw.moving,Raw.Config.set,KeepsBase,baseLock]
      · split
        · simp [KeepsBase,baseLock]
        · split
          · simp [Raw.stop,KeepsBase,baseLock]
          · exact baseAction _ _ _ _

#print axioms baseAction
#print axioms baseStep
end Makoto.S1.Cooperative.Network.Registry.LockStack
