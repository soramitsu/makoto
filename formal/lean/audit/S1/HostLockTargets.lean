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

def countDelta (op : Op) : Raw.Op → Prop
  | .fault _ => True
  | .call _ hold _ _ => increase op = (if hold then 1 else 0)
  | _ => increase op = 0

theorem checkedLock {stmt : Stmt} {code : Raw.Block} {dst : Option Nat} {place : Place}
    {args : List Arg} {i : Nat} (checked : Clear p (stmt :: code))
    (isLock : stmt.kind = .WithLock dst place i args) :
    ∃ f body, p.fns[i]? = some f ∧ f.body = some body := by
  obtain ⟨k,pass⟩ := checked
  cases k with
  | zero => simp [scan] at pass
  | succ k =>
    rw [scan,List.all_cons,Bool.and_eq_true] at pass
    have ok := pass.1
    simp [isLock,defined,Option.isSome_iff_exists,Option.bind_eq_some_iff] at ok
    obtain ⟨body,f,index,hit⟩ := ok
    exact ⟨f,body,index,hit⟩

theorem declaredCall {stmt : Stmt} {code : Raw.Block}
    (checked : Clear p (stmt :: code)) (a : Raw.Advice) :
    countDelta (decode p stmt) (Raw.plan p a stmt) := by
  cases h : stmt.kind with
  | WithLock dst place i args =>
    obtain ⟨_,_,index,body⟩ := checkedLock checked h
    simp only [Raw.plan,decode,h,Raw.invoke,index,body]
    split <;> simp [countDelta,increase]
  | _ =>
    simp only [Raw.plan,decode,h,Raw.invoke,Raw.atom]
    (repeat' split) <;> simp [countDelta,increase]

#print axioms checkedLock
#print axioms declaredCall
end Makoto.S1.Cooperative.Network.Registry.LockStack
