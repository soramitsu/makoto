import HostTaskPositivePark

/-! Exit the completed wait loop. Consume each shared handle in its
    decoded source order, then check the ordinary return through the
    host machine. This does not retire handles still owned by workers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

def dropping (c : Ctrl) (site index : Nat) : Bool :=
  match c.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Drop ⟨i,[]⟩,j,_⟩,_) => site == j && index == i
    | _ => false
  | _ => false

def returning (c : Ctrl) : Bool :=
  match c.live.stack with
  | [.block w] =>
    match Raw.machine.fetch w with
    | some (⟨.Return (some (.Const (.Int "0" .U8))),76,_⟩,_) => true
    | _ => false
  | _ => false

def answered (p : Schema.Program) (u : Start) : Bool :=
  match Machine.perform p u.data.host (.Return (some (.Const (.Int "0" .U8)))) with
  | .ok ⟨v,_,some value⟩ => value == number 0 .U8 && Calls.finish p v.calls value
  | _ => false

def dropBoth (f : Func) (slots : S1.Frame) : Option S1.Frame := do
  let some (.shared (.atomic 2)) := slots 17 | none
  let a ← EchoClose.dropSlot f 17
  guard (a == 17)
  let left := FixedSlots.update slots (some a)
  let some (.shared (.mutex 1)) := left 12 | none
  let m ← EchoClose.dropSlot f 12
  guard (m == 12)
  return FixedSlots.update left (some m)

def endAt (p : Schema.Program) (b : Raw.Budget) (u : Start) : Option (Ctrl × S1.Frame) := do
  guard ((branch u true).isSome)
  let f ← p.fns[10]?
  let e := Raw.step Raw.machine p b {} u.ctrl
  guard (e.status == .running && dropping e.state 74 17)
  let d := Raw.step Raw.machine p b {} e.state
  guard (d.status == .running && dropping d.state 75 12)
  let slots ← dropBoth f u.aux
  let m := Raw.step Raw.machine p b {} d.state
  guard (m.status == .running && returning m.state && answered p u)
  let z := Raw.step Raw.machine p b {} m.state
  guard (z.status == .returned && z.state.ticks == u.ctrl.ticks+4)
  return (z.state,slots)

def finish (p : Schema.Program) (b : Raw.Budget) (u : Start) : Option Mutex.Act := do
  let _ ← endAt p b u
  return .ret (number 0 .U8)

variable {s t : S1.Frame} {i j : Nat} {c : Ctrl}

theorem dropped (ok : dropping c i j = true) :
    ∃ w rest loc next, c.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (⟨.Drop ⟨j,[]⟩,i,loc⟩,next) := by
  unfold dropping at ok
  split at ok <;> try contradiction
  rename_i w rest stack
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1,ok.2]
  exact ⟨w,rest,_,_,stack,by assumption⟩

theorem released (ok : dropBoth f s = some t) :
    s 17 = some (.shared (.atomic 2)) ∧ s 12 = some (.shared (.mutex 1)) ∧
    EchoClose.dropSlot f 17 = some 17 ∧ EchoClose.dropSlot f 12 = some 12 ∧
    t 17 = none ∧ t 12 = none ∧ ∀ i, i ≠ 17 → i ≠ 12 → t i = s i := by
  unfold dropBoth at ok
  split at ok <;> try contradiction
  rename_i atom
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at ok
  obtain ⟨_,a,_,rfl,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i mutex
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,m,_,rfl,rfl⟩ := ok
  refine ⟨atom,mutex,a,m,rfl,rfl,?_⟩
  intro i left right
  simp [FixedSlots.update,left,right]

#print axioms dropped
#print axioms released

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
