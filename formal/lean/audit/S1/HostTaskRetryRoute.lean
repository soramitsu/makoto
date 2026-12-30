import HostCellApproach

/-! The first attempt includes setup, subsequent attempts start
    at the loop header. A negative reply stops after the continue,
    a descriptor stops before the first shared copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


def header (q : Start) : Bool := match q.ctrl.live.stack with
  | [.loop l .top false,.block w] => l.site == 32 && w.pc == 22
  | _ => false

def first (q : Start) := q.ctrl.ticks == 38

def ready (q : Start) : Bool :=
  q.ctrl.live.fid == 10 && q.data.host.calls.live.fid == 10 && vacant q.data &&
    (first q || (decide (54 ≤ q.ctrl.ticks) && header q))

def path (q : Start) (again : Bool) : List Nat :=
  (if first q then setupSites else [32,0,32]) ++
    (if again then [33,34,37,0,38,0,40,41,42,43,44] else acceptSites)

def price (q : Start) (again : Bool) :=
  (if first q then 6 else 0) + (if again then 10 else 13)

def result (again : Bool) (u : Start) : Option Int := do
  let some (Raw.Full.Value.node (.number x .I64) []) := (store u).locals[27]? | none
  if again then guard (decide (x < 0) && header u)
  else guard (decide (0 < x) && sharedCopy u)
  return x

def readAt (b : Raw.Budget) (p : Schema.Program) (f : Func) (q : Start) (again : Bool) :
    Option (Start × Int) := do
  guard (ready q)
  let u ← runPathAt b p f (path q again) q
  guard (u.ctrl.ticks == q.ctrl.ticks + price q again &&
    u.data.host.world.history.length == q.data.host.world.history.length + 1)
  return (u,← result again u)

theorem nonempty (q : Start) (again : Bool) : path q again ≠ [] := by
  unfold path
  split <;> simp [setupSites]

theorem answer (ok : result again u = some x) :
    (store u).locals[27]? = some (.node (.number x .I64) []) ∧
    (if again then x < 0 ∧ header u = true else 0 < x ∧ sharedCopy u = true) := by
  unfold result at ok
  split at ok <;> try contradiction
  cases again <;> simp [guard] at ok ⊢ <;> split at ok <;> simp_all <;> contradiction

theorem actual (ok : readAt b p f q again = some (u,x)) :
    ready q = true ∧ runPathAt b p f (path q again) q = some u ∧
    u.ctrl.ticks = q.ctrl.ticks + price q again ∧
    u.data.host.world.history.length = q.data.host.world.history.length + 1 ∧
    result again u = some x := by
  simp only [readAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,valid,_,ran,_,⟨cost,log⟩,_,status,rfl,rfl⟩ := ok
  exact ⟨valid,ran,cost,log,status⟩


#print axioms nonempty
#print axioms answer
#print axioms actual
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
