import HostTaskVariableRead

/-! Validate the five launch instructions, both root clones and the
    actual relay with the chosen worker budget. No fixed start tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Worker.Joint.Single (cells)
variable {worker : Raw.Budget}

def send (p : Schema.Program) (b worker : Raw.Budget) (q : Start) :
    Option (Start × Start) := do
  guard (sharedCopy q && atLoop q 10 q.ctrl.ticks && vacant q.data)
  let u ← route p b q EchoShared.launch
  guard (u.ctrl.ticks == q.ctrl.ticks + 5 && hole u 35 && decide (u.ctrl.ticks ≤ b.steps))
  let src ← parentSlots q
  let a ← EchoSpawn.prepare p src 3
  let (child,_) ← Relay.run p (EchoSpawn.request src a) 4 7
    (Relay.echo cells a.socket a.limit) worker u
  return (u,child)

structure Dispatches (p : Schema.Program) (b worker : Raw.Budget) (q u c : Start) : Prop where
  copy : sharedCopy q = true
  code : Visits p b q EchoShared.launch u
  elapsed : u.ctrl.ticks = q.ctrl.ticks + 5
  space : u.ctrl.ticks ≤ b.steps
  clear : hole u 35 = true
  memory : u.data = q.data
  frame : u.aux = q.aux
  child : ∃ src a w, parentSlots q = some src ∧ EchoSpawn.prepare p src 3 = some a ∧
    Relay.run p (EchoSpawn.request src a) 4 7 (Relay.echo cells a.socket a.limit)
      worker u = some (c,w)

theorem sent (ok : send p b worker q = some (u,c)) :
    Dispatches p b worker q u c := by
  simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨copy,_⟩,_⟩,_,path,_,⟨⟨cost,free⟩,paid⟩,src,slots,a,made,_,w,ran,rfl,rfl⟩ := ok
  obtain ⟨seen,mem,held⟩ := visited path
  exact ⟨copy,seen,cost,paid,free,mem,held,src,a,w,slots,made,ran⟩

theorem Dispatches.copies (h : Dispatches p b worker q u c) (o : Heap.Oracle) :
    ∃ src a, parentSlots q = some src ∧ EchoSpawn.prepare p src 3 = some a ∧
    EchoShared.cloneArgs src.slots o q.data.next = some (q.data.next,
      EchoShared.values a.mu a.count a.socket a.limit,src.slots) ∧
    ∀ j x, HostSpawn.permits (HostSpawn.reply src (EchoSpawn.request src a) j) x ↔
      HostSpawn.permits src x ∨ ∃ i, j = some i ∧ x = .worker i 14 := by
  obtain ⟨src,a,_,read,made,_⟩ := h.child
  exact ⟨src,a,read,made,(EchoSpawn.window made o q.data.next).2.2.1,
    fun j => (EchoSpawn.resumed made j).2.2.2⟩


#print axioms sent
#print axioms Dispatches.copies
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
