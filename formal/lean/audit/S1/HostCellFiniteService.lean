import HostCellFiniteBytes
import HostCellWorkerProgram

/-! Check the actual service reply, close and counter operation for
    the worker with a nonzero parent. No substitution of its tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def service (p : Schema.Program) := WorkerTurn.serviceAt budget 1 p

def serviceCheck (bs : List UInt8) :
    Option (Schema.Program × Chain × Start × Start) := do
  let (p,s,z,child) ← check bs
  guard (EchoHandoff.verify p && EchoClose.accepts p && (WorkerTurn.first z).status == -1)
  return (p,s,z,child)

structure Serving (p : Schema.Program) (z child w : Start) (g : Func) (b : EchoStart.Body)
    (t : Store) : Prop where
  handoff : Child.Dispatch p g b z budget cells 1 1 child w
  enter : Child.enter p budget child = some w
  point : ∃ sp, EchoStart.Worker p g b sp
  close : ∃ loc sites, EchoClose.Bundle p g loc b.code sites
  declared : EchoClose.accepts p = true
  status : (WorkerTurn.first w).status = -1
  reply : EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (WorkerTurn.first w) t
  active : EchoClose.Live t 1 1
  fired : service p w =
    .atomic 2 3 (EchoCounter.op .service (WorkerTurn.continuation w b t))

variable {p : Schema.Program} {s : Chain} {bytes : List UInt8} {z child w : Start}
    {g : Func} {b : EchoStart.Body} {sp : Span} {t : Store}

theorem serving [Meaning] (worker : EchoStart.Worker p g b sp)
    (d : Child.Dispatch p g b z budget cells 1 1 child w)
    (enter : Child.enter p budget child = some w) (handoff : EchoHandoff.verify p = true)
    (bundle : ∃ decl loc code sites, EchoClose.Bundle p decl loc code sites)
    (closed : EchoClose.accepts p = true) (reply : (WorkerTurn.first z).status = -1) :
    ∃ t, Serving p z child w g b t := by
  obtain ⟨decl,loc,code,sites,close⟩ := bundle
  obtain ⟨g',frame,sender,b',_,_,_,point⟩ := EchoHandoff.verified handoff
  cases Option.some.inj (close.worker.symm.trans worker.receive.worker)
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := WorkerTurn.readback b
  rw [sameCode,WorkerTurn.readback] at sameBody
  cases sameBody
  cases Option.some.inj (close.body.symm.trans worker.body)
  have status : (WorkerTurn.first w).status = -1 := by
    unfold WorkerTurn.first
    rw [d.stable.2.2.1]
    exact reply
  obtain ⟨t,res,live,_,action⟩ :=
    WorkerTurn.issuedAt rfl (by decide) d point handoff close closed (by omega)
  exact ⟨t,d,enter,⟨_,worker⟩,⟨_,_,close⟩,closed,status,res,live,action⟩

theorem serviceFromBytes (ok : serviceCheck bytes = some (p,s,z,child)) :
    (∀ v, Raw.Represents bytes v ↔ v = p) ∧ Spawned p s z child ∧
    ∃ w g b t, Serving p z child w g b t := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [serviceCheck,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,s,z,child,input,_,⟨⟨handoff,close⟩,status⟩,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨unique,spawn⟩ := spawnedFromBytes input
  obtain ⟨g,b,sp,w,point,d,enter,_⟩ := spawn.service
  have read : EchoLock.decode bytes = some p := by
    simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at input
    obtain ⟨_,dec,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := input
    exact dec
  have actual : EchoClose.verify bytes = true := (Option.any_eq_true ..).mpr ⟨p,read,close⟩
  obtain ⟨q,decl,loc,code,sites,decoded,_,bundle⟩ := EchoClose.checked actual
  rw [EchoLock.decodeExact,decoded] at read
  cases read
  exact ⟨unique,spawn,w,g,b,serving point d enter handoff ⟨_,_,_,_,bundle⟩ close status⟩

#print axioms serving
#print axioms serviceFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
