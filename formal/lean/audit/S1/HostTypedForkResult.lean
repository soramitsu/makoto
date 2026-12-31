import HostTypedForkWaiting
import HostTypedWorkerJoin
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {codes : Codes V} {x : System C V} {cfg : Raw.Config C} {a : Answer V}
    {fid : Nat} {s : Pool V}

open Raw.Full

variable {id fuel : Nat} {args : List Raw.Full.Value} {out : Calls.Good} {input : Calls.Oracle}

def balance (b : Raw.Budget) (s : Pool V) : Raw.Budget :=
  {b with steps := b.steps - (s.spent + 1)}

def Received (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (s : Pool V) (cfg : Raw.Config C) (a : Answer V)
    (id : Nat) (v : V) (ticks : Nat) (z : System C V) :=
  z.pool = joined {picked s id with spent := ticks + (s.spent + 1)}
    (waiting s.current id) v ∧ z.stack id = none ∧
    z.stack s.current.id = some (event cur p b s cfg a).state

theorem joinResult {x : System Raw.Window Raw.Full.Value} {cfg : Raw.Config Raw.Window}
    {a : Answer Raw.Full.Value} {codes : Codes Raw.Full.Value}
    (pending : Pending Raw.machine p fid id x) (atPC : x.stack x.pool.current.id = some cfg)
    (what : command Raw.machine p cfg = .sync .TaskJoin) (paid : a.localStep.failed = false)
    (room : x.pool.spent + 1 ≤ b.steps) (target : a.arg = id)
    (ok : Calls.enter p fid args (balance b x.pool) fuel input = .success out) :
    Received Raw.machine p b x.pool cfg a id out.value out.state.ticks
      (Network.run Raw.machine p b codes x (a :: supply unit out.value out.choices)) := by
  have h := waitingOn (codes := codes) pending atPC what paid room target
  obtain ⟨live,clear,fresh,high,parent,_,_⟩ := pending
  let y := tick Raw.machine p b codes x a
  have pool : y.pool = picked x.pool id := h.1
  have child : y.pool.current.id = id := by rw [pool]; rfl
  have done := delivers ok codes y (waiting x.pool.current id)
    (by rw [pool]; exact live) (by rw [pool]; exact clear)
    (by rw [child]; exact h.2.1) (by rw [child]; omega)
    (by rw [child]; exact Nat.ne_of_lt fresh) (by rw [pool];rfl)
    (by rw [child];rfl) parent
  have cost : y.pool.spent = x.pool.spent + 1 := by rw [pool]; rfl
  have same : {(balance b x.pool) with steps := (balance b x.pool).steps + y.pool.spent} = b := by
    rw [cost]
    simp [balance,Nat.sub_add_cancel room]
  rw [same,child,cost,pool] at done
  exact ⟨done.1,done.2.1,done.2.2.trans h.2.2⟩

#print axioms joinResult
end Makoto.S1.Cooperative.Network.Typed.Fork
