import HostCellWorkerAnswer

/-! Resume the worker with the word returned by the atomic transition.
    One turn without further shared actions runs the scalar tail,
    checks both releases, returns to the closure and finishes task 2. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w q : Start} {o : Heap.Oracle}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}
  {t : Store} {x : Int} {sp : Span}

/-- Check the actual auxiliary frame before erasing the two handles.
    The caller has no saved shared arguments. -/
def release (f : Func) (slots : S1.Frame) : Option S1.Frame := do
  guard ((slots 0).isNone && (slots 3).isNone && clearAfterArgs slots)
  let some (.shared (.atomic 2)) := slots 2 | none
  let a ← EchoClose.dropSlot f 2
  guard (a == 2)
  let left := FixedSlots.update slots (some a)
  let some (.shared (.mutex 1)) := left 1 | none
  let m ← EchoClose.dropSlot f 1
  guard (m == 1)
  return FixedSlots.update left (some m)

theorem cleared (close : EchoClose.Bundle p g loc b.code sites)
    (held : q.aux = Child.rights cells.mu cells.atom) :
    release g q.aux = some (fun _ => none) := by
  have rel := EchoClose.released close.roots cells.mu cells.atom
  rw [held]
  have all : FixedSlots.update (FixedSlots.update (Child.rights cells.mu cells.atom)
      (some 2)) (some 1) = (fun _ => none) := by
    funext i
    match i with | 0 | 1 | 2 | _+3 => rfl
  rw [← all]
  have vacancy : clearAfterArgs (Child.rights cells.mu cells.atom) = true := by decide
  simp only [release,rel.atomic.1,rel.mutex.1,vacancy]
  rfl

def finishData (p : Schema.Program) (m : Mem) : Bool :=
  match HostLive.Machine.perform p m (.Return none) with
  | .ok ⟨v,_,none⟩ =>
    match HostLive.Machine.perform p v (.Return none) with
    | .ok ⟨u,_,some value⟩ => value == Raw.Full.unit && Calls.finish p u.calls value
    | _ => false
  | _ => false

def quietExit (p : Schema.Program) (q : Start) : Option S1.Frame := do
  guard (EchoClose.accepts p && q.ctrl.ticks == 20 && q.ctrl.live.fid == 7)
  let .block ⟨_,7⟩ :: [] := q.ctrl.live.stack | none
  let f ← p.fns[7]?
  let m ← perform p scalarOps q.data.host
  let v ← noSignal m
  let vacant ← release f q.aux
  let c ← EchoStart.run p root.budget tailPlan q.ctrl
  let .returned := (Raw.step Raw.machine p root.budget {} c).status | none
  guard (finishData p v)
  return vacant

def handle (p : Schema.Program) (q : Start) : Act :=
  if q.ctrl.ticks == 20 then
    if (quietExit p q).isSome then .ret Raw.Full.unit else .fault .invalid
  else service p q

theorem ready (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p g b sp) (close : EchoClose.Bundle p g loc b.code sites)
    (accepted : EchoClose.accepts p = true) (h : EchoClose.Live t 1 0)
    (range : Raw.Data.inRange .U64 x = true) :
    quietExit p (continuation w b t 35 (EchoCounter.word x)) = some (fun _ => none) := by
  let q := continuation w b t 35 (EchoCounter.word x)
  have erased := cleared (q := q) close d.held.2
  obtain ⟨_,localOk,next⟩ := localTail d worker close h range
  change perform p scalarOps q.data.host = _ at localOk
  obtain ⟨u,v,_,_,_,run,last⟩ := returns d close
  have done : finishData p (memory w t (returned w t x)) = true := by
    simp only [finishData,reply d close h x,(answer worker w t x).1,(answer worker w t x).2]
    rfl
  change quietExit p q = _
  have ran : EchoStart.run p root.budget tailPlan q.ctrl = some ⟨u,[],26⟩ := run
  have steps : q.ctrl.ticks = 20 := rfl
  have name : q.ctrl.live.fid = 7 := rfl
  have top : q.ctrl.live.stack = [.block ⟨b.code,7⟩] := rfl
  simp only [quietExit,accepted,steps,name,top,beq_self_eq_true,Bool.and_self,guard,if_true,pure,
    Option.bind_eq_bind,Option.bind_some,close.worker,localOk,next,erased,ran,last,done]

theorem responds (held : q.aux = Child.rights cells.mu cells.atom)
    (name : q.ctrl.live.fid = 7) (cost : q.ctrl.ticks = 20) :
    (Choices.machine p o (handle p)).dispatch q = handle p q := by
  have no : launchCheck q = false := by simp [launchCheck,atLoop,name]
  have miss : advance p root.budget q (.take 12 8 24 7) = none := by simp [advance,name,guard]
  have notMade : Mutex.make p root.budget q = none := by simp [Mutex.make,miss]
  have outside : locateAt p o q = none := by simp [locateAt,no,guard]
  have old : (Choices.legacy p o).dispatch q = .fault .invalid := by
    simp [Choices.legacy,combined,held,Child.rights,Mutex.dispatch,notMade,Mutex.wrap,
      rest,cost,name,dispatch,outside]
  have free : spent Raw.machine root.budget q.ctrl = false := by
    unfold spent
    split <;> simp [cost,root]
  simp [Choices.machine,old,Choices.route,free,name]

#print axioms cleared
#print axioms ready
#print axioms responds
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
