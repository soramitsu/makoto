import HostMutexEntry
import HostCellCounterCode

/-! Reuse the same parent state, oracle and control cursor. The second
    allocation is reachable only when the mutex wrapper was granted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

structure Chain where
  first : Ticket
  ctrl : Raw.Config Raw.Window
  next : Raw.Config Raw.Window
  yes : Raw.Config Raw.Window
  no : Raw.Config Raw.Window

def Chain.mid (s : Chain) (o : Heap.Oracle) := s.first.accepted o

def Chain.sent (s : Chain) (o : Heap.Oracle) :=
  counterResult o (s.mid o) s.ctrl s.next 2 3

def Chain.success (s : Chain) (o : Heap.Oracle) :=
  installed (s.sent o) s.yes .atomic (EchoShared.counter 2 3)

def Chain.failed (s : Chain) (o : Heap.Oracle) :=
  denied (s.sent o) s.no .atomic

def Chain.declined (s : Chain) (o : Heap.Oracle) := s.first.rejected o

def join (p : Schema.Program) : Option Chain := do
  let t ← openWindow p
  let q := t.accepted grant
  let (ctrl,next) ← counterPath p root.budget q
  let u := counterResult grant q ctrl next 2 3
  guard (hole u 15 && hole u 16 && hole u 17)
  let yes ← unwrapPath p root.budget u .atomic true
  let no ← unwrapPath p root.budget u .atomic false
  return ⟨t,ctrl,next,yes,no⟩

structure Ready (p : Schema.Program) (s : Chain) : Prop where
  first : Window p s.first
  counter : ∀ o, counterPath p root.budget (s.mid o) = some (s.ctrl,s.next)
  tmp : ∀ o, hole (s.sent o) 15 = true
  bind : ∀ o, hole (s.sent o) 16 = true
  dst : ∀ o, hole (s.sent o) 17 = true
  yes : ∀ o, unwrapPath p root.budget (s.sent o) .atomic true = some s.yes
  no : ∀ o, unwrapPath p root.budget (s.sent o) .atomic false = some s.no

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}

theorem joined (ok : join p = some s) : Ready p s := by
  simp only [join,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,first,_,_,counter,_,⟨⟨tmp,bind⟩,dst⟩,_,yes,_,no,rfl⟩ := ok
  exact ⟨opened first,fun _ => counter,fun _ => tmp,fun _ => bind,fun _ => dst,
    fun _ => yes,fun _ => no⟩

theorem Ready.mutex (h : Ready p s) (pass : o 0 = true) :
    unwrap p root.budget (s.first.sent o) .mutex = some (s.mid o,none) ∧
    Separate (s.mid o) ∧ (s.mid o).aux 12 = some (wrapped (handle 1)) ∧
    (s.mid o).data.next = 1 := by
  obtain ⟨_,_,_,cursor,yes,_⟩ := h.first.options o
  exact ⟨(yes pass).1,(yes pass).2.1,(yes pass).2.2,cursor⟩

theorem Ready.atomic (h : Ready p s) (pass : o 0 = true) :
    Separate (s.sent o) ∧ (s.sent o).aux 12 = some (wrapped (handle 1)) ∧
    (s.sent o).aux 14 = some (.optional (if o 1 then some (wrapped (EchoShared.counter 2 3)) else none)) ∧
    (s.sent o).data.next = 2 := by
  obtain ⟨_,sep,first,cursor⟩ := h.mutex pass
  obtain ⟨_,good,_,_,_,size,_,value,prior,_⟩ := counterSlots (h.counter o) sep o 2 3
  rw [cursor] at value size
  exact ⟨good,(prior 12 (by decide) (by decide)).trans first,value,size⟩

theorem Ready.finish (h : Ready p s) (pass : o 0 = true) (second : o 1 = true) :
    unwrap p root.budget (s.sent o) .atomic = some (s.success o,none) ∧
    Separate (s.success o) ∧ (s.success o).aux 12 = some (wrapped (handle 1)) ∧
    (s.success o).aux 17 = some (wrapped (EchoShared.counter 2 3)) ∧
    (s.success o).data.next = 2 := by
  obtain ⟨sep,prior,held,cursor⟩ := h.atomic pass
  rw [if_pos second] at held
  obtain ⟨ran,safe⟩ := unwrapOk (h.yes o) sep held rfl (by decide)
    (h.bind o) (h.tmp o) (h.dst o)
  exact ⟨ran,safe,prior,rfl,cursor⟩

theorem Ready.fail (h : Ready p s) (pass : o 0 = true) (second : o 1 = false) :
    unwrap p root.budget (s.sent o) .atomic = some (s.failed o,some (number 2 .U8)) ∧
    Separate (s.failed o) ∧ (s.failed o).aux 12 = none ∧ (s.failed o).aux 14 = none ∧
    (s.failed o).data.next = 2 := by
  obtain ⟨sep,prior,held,cursor⟩ := h.atomic pass
  rw [if_neg (by simp [second])] at held
  obtain ⟨ran,safe⟩ := unwrapDenied (h.no o) sep held
    (fun _ => ⟨handle 1,prior,rfl,by decide⟩)
  exact ⟨ran,safe,rfl,rfl,cursor⟩

theorem Ready.early (h : Ready p s) (stop : o 0 = false) :
    unwrap p root.budget (s.first.sent o) .mutex = some (s.declined o,some (number 2 .U8)) ∧
    Separate (s.declined o) ∧ (s.declined o).aux 9 = none ∧ (s.declined o).data.next = 1 := by
  obtain ⟨_,_,_,cursor,_,no⟩ := h.first.options o
  exact ⟨(no stop).1,(no stop).2.1,(no stop).2.2,cursor⟩

#print axioms joined
#print axioms Ready.finish
#print axioms Ready.fail
#print axioms Ready.early
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
