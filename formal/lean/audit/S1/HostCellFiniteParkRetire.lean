import HostCellFiniteParkTask
import HostCellFiniteRetire

/-! Reclaim the worker-complete registry for either early poll order.
    The parent still has its saved zero while the registry already
    contains one. The projection accounts for the two parent drops
    separately from the cooperative wake and raw instruction stream. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f decl : Func} {s : Chain} {z child w g : Start}
    {body : EchoStart.Body} {t : Store} {bs : List UInt8} {name : Nat → Nat}

theorem cleared (cert : Detach.Checked p f s z child g)
    (h : Serving p z child w decl body t) (different : name 1 ≠ name 2) :
    Retire.Cleared p name (finished (counted p s z child g w body t)) (Detach.resume p g 0) := by
  let start := Detach.granted s z child
  let loaded := Detach.result start p g 0
  let r := counted p s z child g w body t
  let v := finished r
  let q := Detach.resume p g 0
  have selected := concrete cert h
  have live : v.tasks.read 1 = some (.live 10 q) := selected.retained
  have done : v.tasks.read 2 = some (.done 14 Raw.Full.unit) := selected.done
  have count : Again.Count v 1 := selected.incremented
  obtain ⟨_,pending⟩ := waiting cert h.initial
  have initial : Retire.Resident p start := Retire.initial cert.spawn.setup z child
  have old : Again.Count start 0 := pending.count
  have loadedOk : Registry p loaded := by
    exact Tasks.Table.Valid.replace initial.typed old (y := ⟨.atomic,3,EchoCounter.word 0⟩)
      (by intro same; contradiction)
  have zero : Again.Count loaded 0 := rfl
  have present : Retire.Resident p v := by
    refine ⟨?_,initial.mutex,initial.cells,initial.tasks⟩
    exact Tasks.Table.Valid.replace loadedOk zero (y := ⟨.atomic,3,EchoCounter.word 1⟩)
      (by intro same; contradiction)
  have rest (i : Nat) (one : i ≠ 1) (two : i ≠ 2) : v.tasks.read i = none := by
    simp [v,finished,r,counted,Detach.result,EchoCounter.after,Tasks.Pool.replaceCell,
      Tasks.Pool.resume,Tasks.Table.put,one,two,pending.rest i one two]
  have blank := rest 0 (by decide) (by decide)
  obtain ⟨_,_,_,_,parent,_⟩ := cert.steps
  have frame : q.aux = fixed := parent.frame
  have holds := Retire.aligned different present.tasks blank live done frame
  have paid := Retire.released different
  have gone := Retire.erasedBoth different present count
  refine ⟨present,count,live,done,rest,frame,holds,paid,gone,?_⟩
  change Retire.project name v = some (Retire.residual v)
  have slots : Retire.parentSlots fixed = true := by decide
  unfold Again.Count at count
  simp [Retire.project,different,present.tasks,present.cells,blank,live,done,frame,slots,present.mutex,
    count,paid.counter,gone.counter,paid.mutex,gone.mutex,guard]

theorem retireFromBytes {a u : Start} {b : Raw.Budget}
    (parent : Detach.check bs = some (p,f,s,z,child,g))
    (job : serviceCheck bs = some (p,s,z,child))
    (cut : Detach.Cutoff p f g 0 a u) (tag : declaration p = true)
    (free : hole u 48 = true) (room : 129 ≤ b.steps) (different : name 1 ≠ name 2) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ q r, Worker p f s g q r ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (finished r)) ∧
      (∀ now cancel timeout, Delivery p b u q now cancel timeout) ∧
      (resume p b u).ctrl.ticks = 129 ∧
      (store (resume p b u)).locals[48]? = some (number 0 .I64) ∧
      Retire.Cleared p name (finished r) (Detach.resume p g 0) := by
  obtain ⟨unique,cert⟩ := Detach.fromBytes parent
  obtain ⟨_,_,w,decl,body,t,h⟩ := serviceFromBytes job
  have selected := concrete cert h
  exact ⟨unique,_,_,selected,.step selected.reached selected.returnStep,
    complete cut tag free room selected.target,(switched cut tag free room).2.1,
    (installed free p b).2.1,cleared cert h different⟩

#print axioms cleared
#print axioms retireFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
