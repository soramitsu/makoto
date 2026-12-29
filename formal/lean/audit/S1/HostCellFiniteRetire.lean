import HostCellFiniteRetireOwners

/-! Ownership projection at the successful poll, after task 2 has
    finished. The two releases are the parent's remaining cleanup.
    They are separate from the task transition relation and do not
    extend the parent's instruction budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Again (mark Phase)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open SharedHeap.Schedule (Aligned)
open Mutex.Lifetime.Retire (Cells erase)
open Owners (baseTable)

def parentSlots (slots : S1.Frame) : Bool :=
  match slots 12,slots 17 with
  | some (.shared (.mutex 1)),some (.shared (.atomic 2)) =>
    (List.range 48).all fun i => i == 12 || i == 17 || (slots i).isNone
  | _,_ => false

/-- Reconstruct the two live parent wrappers only after checking the
    whole auxiliary window, both tasks and their registry payloads. -/
def project (name : Nat → Nat) (r : Table) : Option Cells := do
  guard (name 1 != name 2 && r.tasks.next == 3 && r.cells.next == 3 && (r.tasks.read 0).isNone)
  let some (.live 10 q) := r.tasks.read 1 | none
  let some (.done 14 result) := r.tasks.read 2 | none
  guard (result == Raw.Full.unit && parentSlots q.aux)
  let some ⟨.mutex,2,mu⟩ := r.cells.read 1 | none
  let some ⟨.atomic,3,count⟩ := r.cells.read 2 | none
  guard (mu == EchoLock.stats 0 0 && count == EchoCounter.word 1)
  let a ← SharedHeap.drop (baseTable name) 17
  let cells ← erase name a r.cells 2
  let t ← SharedHeap.drop a 12
  erase name t cells 1

structure Cleared (p : Schema.Program) (name : Nat → Nat) (r : Table) (q : Start) : Prop where
  resident : Resident p r
  counter : Again.Count r 1
  parent : r.tasks.read 1 = some (.live 10 q)
  worker : r.tasks.read 2 = some (.done 14 Raw.Full.unit)
  rest : ∀ i, i ≠ 1 → i ≠ 2 → r.tasks.read i = none
  frame : q.aux = fixed
  owners : Aligned (Mutex.Lifetime.owners name) (baseTable name) r.tasks
  released : Released name
  erased : Erased name r
  projected : project name r = some (residual r)

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {r : Table} {name : Nat → Nat}

theorem cleanup (h : Waiting p f z g r 3) (reg : Resident p r)
    (frame : (Detach.resume p g 1).aux = fixed) (different : name 1 ≠ name 2) :
    Cleared p name (polled p g r 3) (Detach.resume p g 1) := by
  let v := polled p g r 3
  let q := Detach.resume p g 1
  have live : v.tasks.read 1 = some (.live 10 q) := h.poll.2.1
  have done : v.tasks.read 2 = some (.done 14 Raw.Full.unit) := completion h
  have rest (i : Nat) (one : i ≠ 1) (two : i ≠ 2) : v.tasks.read i = none := by
    simp [v,polled,Detach.result,EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,
      Tasks.Table.put,one,h.rest i one two]
  have blank := rest 0 (by decide) (by decide)
  have present : Resident p v := polledResident reg h
  have count : Again.Count v 1 := rfl
  have holds := aligned different present.tasks blank live done frame
  have paid := released different
  have gone := erasedBoth different present count
  refine ⟨present,count,live,done,rest,frame,holds,paid,gone,?_⟩
  change project name v = some (residual v)
  change q.aux = fixed at frame
  have slots : parentSlots fixed = true := by decide
  unfold Again.Count at count
  simp [project,different,present.tasks,present.cells,blank,live,done,frame,slots,present.mutex,
    count,paid.counter,gone.counter,paid.mutex,gone.mutex,guard]

theorem fromBytes (parent : Detach.check bs = some (p,f,s,z,child,g))
    (job : serviceCheck bs = some (p,s,z,child)) (different : name 1 ≠ name 2) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∃ r, Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧ Waiting p f z g r 3 ∧
      let v := polled p g r 3
      (∀ out, Choices.Chosen (full p f) r 1 out ↔ out = .running v) ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running v) ∧
      (Detach.resume p g 1).aux = fixed ∧ Cleared p name v (Detach.resume p g 1) := by
  obtain ⟨unique,cert⟩ := Detach.fromBytes parent
  obtain ⟨_,_,w,decl,b,t,served⟩ := serviceFromBytes job
  obtain ⟨start,h⟩ := waiting cert served.initial
  obtain ⟨r,reach,wait,reg⟩ := beforePoll start (initial cert.spawn.setup z child) h (by decide)
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  have frame : (Detach.resume p g 1).aux = fixed := pending.frame
  obtain ⟨_,_,found,fire⟩ := (wait.poll.1 _).mpr rfl
  exact ⟨unique,r,reach,wait,wait.poll.1,.step reach (.schedule found fire),frame,
    cleanup wait reg frame different⟩

#print axioms cleanup
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
