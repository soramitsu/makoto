import HostTaskEchoIssued

/-! At the copy preceding a spawn the poll word counts successful
    accepts. The host history counts the initial calls, all accepts
    and one close per denial. The control clock distinguishes those
    closes from failed accepts. Refuse a saturated poll word. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

open Again
namespace Cycle
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


structure Stamp where
  prior : Nat
  denied : Nat
  retries : Nat
  deriving DecidableEq, BEq, Repr

def Stamp.count (s : Stamp) := s.prior + 1
def Stamp.history (s : Stamp) := 4 + s.prior + s.denied + s.retries
def Stamp.ticks (s : Stamp) := 57 + 22*s.prior + 4*s.denied + 10*s.retries
def Stamp.fresh (s : Stamp) := 2 + (s.prior - s.denied)
def Stamp.valid (s : Stamp) : Prop := s.denied ≤ s.prior ∧ s.count < 18446744073709551615

def Stamp.next (s : Stamp) (yes : Bool) (misses : Nat) : Stamp :=
  ⟨s.prior+1,if yes then s.denied else s.denied+1,s.retries+misses⟩

variable {s v : Stamp} {yes : Bool} {misses : Nat}

theorem Stamp.unique (n : s.count = v.count) (h : s.history = v.history)
    (t : s.ticks = v.ticks) : s = v := by
  cases s
  cases v
  simp only [Stamp.count,Stamp.history,Stamp.ticks] at n h t
  simp only [Stamp.mk.injEq]
  omega

theorem Stamp.freshStep (ok : s.valid) :
    (s.next yes misses).fresh = if yes then s.fresh + 1 else s.fresh := by
  unfold Stamp.valid at ok
  cases yes <;> simp [Stamp.next,Stamp.fresh] <;> omega

theorem Stamp.clockStep (s : Stamp) (yes : Bool) (misses : Nat) :
    (s.next yes misses).ticks = s.ticks + (if yes then 22 else 26) + 10*misses ∧
    (s.next yes misses).history = s.history + (if yes then 1 else 2) + misses := by
  cases yes <;> simp [Stamp.next,Stamp.ticks,Stamp.history] <;> omega

def recover (n h t : Nat) : Option Stamp := do
  let prior := n-1
  let extra := h - (4 + prior)
  let wait := t - (57 + 22*prior)
  let retries := (wait - 4*extra) / 6
  let s : Stamp := ⟨prior,extra-retries,retries⟩
  guard (decide (s.denied ≤ s.prior ∧ s.count < 18446744073709551615) &&
    s.count == n && s.history == h && s.ticks == t)
  return s

theorem recovered {n h t : Nat} (ok : recover n h t = some s) :
    s.valid ∧ s.count = n ∧ s.history = h ∧ s.ticks = t := by
  simp only [recover,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨⟨⟨good,count⟩,history⟩,ticks⟩,rfl⟩ := ok
  exact ⟨good,count,history,ticks⟩

theorem Stamp.recoverable (ok : s.valid) :
    recover s.count s.history s.ticks = some s := by
  have valid := ok
  simp only [Stamp.valid,Stamp.count] at valid
  have eq :
      (s.ticks - (57 + 22*s.prior) - 4*(s.history - (4+s.prior))) / 6 = s.retries := by
    unfold Stamp.history Stamp.ticks
    omega
  have count : s.count - 1 = s.prior := rfl
  have denied : s.history - (4+s.prior) - s.retries = s.denied := by
    unfold Stamp.history
    omega
  cases s with
  | mk prior refusals retries =>
    unfold recover
    simp only [count,eq,denied]
    simp [guard,Stamp.count,valid.1,valid.2]

#print axioms Stamp.unique
#print axioms Stamp.freshStep
#print axioms Stamp.clockStep
#print axioms recovered
#print axioms Stamp.recoverable
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
