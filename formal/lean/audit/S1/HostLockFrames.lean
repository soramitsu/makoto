import HostLockSource

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

/-- Each suspended lock callback requires one held cell. The
    bound is one-sided because a bodyless callee creates no frame. -/
def pending (q : Raw.Config C) := (q.live :: q.saved).countP Raw.Frame.unlock

def increase : Op → Nat
  | .enterLock => 1
  | _ => 0

def Depth (n : Nat) (op : Op) (e : Raw.Event C) : Prop :=
  match e.status with
  | .running => pending e.state ≤ n + increase op
  | .switched => if e.mark = .ret then n = pending e.state + 1 else pending e.state = n
  | _ => True

def permits (op : Op) : Raw.Op → Prop
  | .call _ true _ _ => op = .enterLock
  | _ => True

theorem plannedCall (p : Program) (a : Raw.Advice) (stmt : Stmt) :
    permits (decode p stmt) (Raw.plan p a stmt) := by
  cases h : stmt.kind <;>
    simp only [Raw.plan,decode,h,Raw.invoke,Raw.atom] <;>
    (repeat' split) <;> simp [permits]

theorem rawAction (step : Raw.Op) (valid : permits op step) :
    Depth (pending cfg) op (Raw.act cur b cfg step) := by
  cases step with
  | call fid lock fold code =>
    cases lock
    · simp only [Raw.act]
      split <;> simp [Depth,pending,Raw.start]
    · change op = .enterLock at valid
      subst op
      simp only [Raw.act]
      split <;> simp [Depth,pending,Raw.start,increase]
  | ret =>
    cases saved : cfg.saved with
    | nil => simp [Raw.act,saved,Depth]
    | cons caller more =>
      cases release : cfg.live.unlock <;> simp [Raw.act,saved,release,Depth,pending]
  | jump d leave =>
    simp only [Raw.act]
    split <;> simp [Depth,Raw.moving,pending,Raw.Config.set,List.countP_cons]
  | _ =>
    simp [Raw.act,Depth,Raw.stop,Raw.moving,pending,Raw.Config.set,List.countP_cons]

#print axioms plannedCall
#print axioms rawAction
end Makoto.S1.Cooperative.Network.Registry.LockStack
