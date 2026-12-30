import HostTaskCycleCharge

/-! A dynamic offer uses the same four cloned arguments for
    every round. Recover both root handles and the positive
    socket from the current state before booting a child. -/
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

variable {s : Stamp}

def launch (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Stamp × Start × Start) := do
  let s ← atCopy q
  let u ← route p b q EchoShared.launch
  guard (u.ctrl.ticks == q.ctrl.ticks + 5 && hole u 35)
  let src ← parentSlots q
  let a ← EchoSpawn.prepare p src 3
  let (child,_) ← Relay.run p (EchoSpawn.request src a) 4 7
    (Relay.echo cells a.socket a.limit) root.budget u
  return (s,u,child)

structure Launch (p : Schema.Program) (b : Raw.Budget) (q : Start) (s : Stamp)
    (u c : Start) : Prop where
  start : atCopy q = some s
  seen : Visits p b q EchoShared.launch u
  cost : u.ctrl.ticks = q.ctrl.ticks + 5
  clear : hole u 35 = true
  unchanged : u.data = q.data ∧ u.aux = q.aux
  copies : ∃ src a w, parentSlots q = some src ∧ EchoSpawn.prepare p src 3 = some a ∧
    Relay.run p (EchoSpawn.request src a) 4 7 (Relay.echo cells a.socket a.limit)
      root.budget u = some (c,w)

theorem launched (ok : launch p b q = some (s,u,c)) : Launch p b q s u c := by
  simp only [launch,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,stamp,_,path,_,⟨cost,free⟩,src,slots,a,request,_,w,sent,rfl,rfl,rfl⟩ := ok
  obtain ⟨seen,mem,held⟩ := visited path
  exact ⟨stamp,seen,cost,free,⟨mem,held⟩,src,a,w,slots,request,sent⟩

theorem Launch.captured (h : Launch p b q s u c) (o : Heap.Oracle) :
    ∃ src a, parentSlots q = some src ∧ EchoSpawn.prepare p src 3 = some a ∧
    EchoShared.cloneArgs src.slots o q.data.next = some (q.data.next,
      EchoShared.values a.mu a.count a.socket a.limit,src.slots) ∧
    ∀ j x, HostSpawn.permits (HostSpawn.reply src (EchoSpawn.request src a) j) x ↔
      HostSpawn.permits src x ∨ ∃ i, j = some i ∧ x = .worker i 14 := by
  obtain ⟨src,a,_,read,made,_⟩ := h.copies
  exact ⟨src,a,read,made,(EchoSpawn.window made o q.data.next).2.2.1,
    fun j => (EchoSpawn.resumed made j).2.2.2⟩

theorem Launch.child (h : Launch p b q s u c) :
    Raw.beginAt Raw.machine p 14 = some c.ctrl ∧ c.ctrl.ticks = 0 ∧
    c.aux 1 = some (.shared (.mutex 1)) ∧ c.aux 2 = some (.shared (.atomic 2)) ∧
    ∃ x, Relay.Entry.Socket.descriptor q = some x ∧
      (store c).locals[0]? = some (number x .I64) := by
  obtain ⟨src,a,w,read,made,sent⟩ := h.copies
  have sock := (EchoSpawn.checked.mp made).2.1.2.2.1
  have initial : Relay.Entry.Socket.descriptor q = some a.socket := by
    unfold parentSlots at read
    split at read <;> try contradiction
    rename_i x saved
    split at read <;> try contradiction
    cases read
    have eq : some (S1.Value.num .i64 x) = some (S1.Value.num .i64 a.socket) := sock
    simp only [S1.Value.num,Option.some.injEq,S1.Value.scalar.injEq] at eq
    cases eq
    exact Relay.Entry.Socket.loaded saved
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,g,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  have base : Raw.beginAt Raw.machine p 14 = some ctrl := opened
  refine ⟨base,?_,rfl,rfl,a.socket,initial,rfl⟩
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at base
  obtain ⟨_,_,_,_,rfl⟩ := base
  rfl

theorem Launch.fork (h : Launch p b q s u c) (up : Contains big b) :
    ∃ z, Fork p big q c (Mutex.Accept.back u) z :=
  visitsFork (args := [.copy 50 31 32 12,.move 51 32 31,.copy 52 33 31 17,.move 53 34 33])
    (site := 54) (dst := 35) (socket := 27) (mu := 32) (atom := 34) (index := 21)
    up h.child.1 h.seen

theorem Launch.backTo (h : Launch p b q s u c) (free : Separate q) (j : Post.Task) :
    Separate (Mutex.Accept.back u j) := by
  obtain ⟨mem,aux⟩ := h.unchanged
  intro i has
  by_cases eq : i = 35
  · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.clear).1
  simp [Mutex.Accept.back,setSlot,eq,aux] at has
  simp [Mutex.Accept.back,store,mem]
  exact free i has

#print axioms launched
#print axioms Launch.captured
#print axioms Launch.child
#print axioms Launch.fork
#print axioms Launch.backTo
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
