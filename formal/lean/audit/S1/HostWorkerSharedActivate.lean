import HostWorkerSharedEntry

/-! A genuine capture at either waiter value passes the scheduler's
    activation check. This constructs the continuation from Core,
    without assuming a successful activation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
abbrev duo := Worker.Joint.Single.cells
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {c : Cells} {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

theorem fields [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoStart.Worker p g body sp) :
    q.ctrl.live.fid = 14 ∧ q.ctrl.ticks = 0 ∧ q.data.host.calls.room = b.depth-1 ∧
      workerCall q = true ∧ (store q).locals = (Child.scalars x y).locals ∧
      (store w).locals = (EchoStart.entry x y).locals := by
  have d := call.carried
  obtain ⟨h,args,u,v,slot,code,atStart,_⟩ := d.controls
  have correct : workerCall q = true := by
    have checked := (Bool.and_eq_true_iff.mp point.closure).1
    unfold Closure.accepts at checked
    rw [slot,point.receive.worker] at checked
    simp [code,EchoClosure.callBody] at checked
    simp [workerCall,atStart,Child.start,EchoClosure.caller,EchoClosure.callBody,checked.2]
  refine ⟨by rw [atStart]; rfl,by rw [atStart]; rfl,?_,correct,?_,?_⟩
  · have made := call.raw
    simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at made
    obtain ⟨_,_,_,_,_,_,rfl⟩ := made
    rfl
  · unfold store
    rw [d.caller]
  · unfold store
    rw [d.service]

theorem accepts [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoStart.Worker p g body sp) (pos : 0 < x) (waiter : y = 0 ∨ y = 1) :
    capture q = some (x,y) ∧ activate p b q = some w := by
  obtain ⟨fid,tick,depth,raw,fields,worker⟩ := fields call point
  have d := call.carried
  have socket : (store q).locals[0]? = some (number x .I64) := by rw [fields]; rfl
  have waiting : (store q).locals[3]? = some (number y .U64) := by rw [fields]; rfl
  have empty : clearAfterArgs (Child.rights duo.mu duo.atom) = true := by rfl
  have snap : capture q = some (x,y) := by
    rw [capture,d.held.1,socket,waiting]
    have id : (y == 0 || y == 1) = true := by simpa using waiter
    change (do
      guard (workerCall q && clearAfterArgs (Child.rights duo.mu duo.atom) && decide (0 < x) &&
        Raw.Data.inRange .I64 x && (y == 0 || y == 1) && (store q).locals == (Child.scalars x y).locals)
      some (x,y)) = _
    simp [raw,empty,pos,d.ranges.1,id,fields,guard]
  have left : (store w).locals[0]? = some (number x .I64) := by rw [worker]; rfl
  have right : (store w).locals[3]? = some (number y .U64) := by rw [worker]; rfl
  refine ⟨snap,?_⟩
  simp [activate,fid,tick,depth,snap,call.call,d.space,left,right,guard]

theorem starts [Meaning] (entry : Launch.inspect p = some (f,decl))
    (point : EchoStart.Worker p g body sp)
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true)
    (waiter : y = 0 ∨ y = 1) (z : Start) (step : 0 < b.steps) (depth : 1 < b.depth) :
    ∃ q w, Transfer p f g decl body b duo x y z q w ∧
      capture q = some (x,y) ∧ activate p b q = some w ∧ Activated p b q w ∧
      (∀ m : Mutex.Machine, m.dispatch q = .fault .invalid →
        (enable p b m).dispatch q = .next w) := by
  have tag : Raw.Data.inRange .U64 y = true := by rcases waiter with rfl|rfl <;> decide
  obtain ⟨q,w,done⟩ := launch entry point (by omega : 0 ≤ x) signed tag duo z step depth
  obtain ⟨read,ran⟩ := accepts done point pos waiter
  exact ⟨q,w,done,read,ran,activated ran,fun _ rejected => (rechecked rejected ran).1⟩

#print axioms fields
#print axioms accepts
#print axioms starts
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
