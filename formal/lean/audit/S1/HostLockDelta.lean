import HostLockTargets

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def Balanced (n : Nat) (op : Op) (e : Raw.Event C) :=
  e.status = .running → pending e.state = n + increase op

theorem exactAction (step : Raw.Op) (ok : countDelta op step) :
    Balanced (pending cfg) op (Raw.act cur b cfg step) := by
  cases step with
  | call fid lock fold code =>
    cases lock <;> simp [countDelta] at ok <;>
      simp only [Raw.act] <;> split <;>
      simp [Balanced,pending,Raw.start,ok,List.countP_cons]
  | ret =>
    change increase op = 0 at ok
    cases saved : cfg.saved with
    | nil => simp [Raw.act,saved,Balanced]
    | cons caller more =>
      cases rel : cfg.live.unlock <;> simp [Raw.act,saved,rel,Balanced,pending,ok,List.countP_cons]
  | jump d leave =>
    change increase op = 0 at ok
    simp only [Raw.act]
    split <;> simp [Balanced,Raw.moving,pending,Raw.Config.set,List.countP_cons,ok]
  | switch | fault => simp [Raw.act,Balanced,Raw.stop]
  | _ =>
    change increase op = 0 at ok
    simp [Raw.act,Balanced,Raw.moving,pending,Raw.Config.set,List.countP_cons,ok]

#print axioms exactAction
end Makoto.S1.Cooperative.Network.Registry.LockStack
