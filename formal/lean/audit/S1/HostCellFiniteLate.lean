import HostCellFiniteParkTask
import HostCellFiniteRetire

/-! The parent may observe one after the worker increments the cell
    but before the worker signals. Selecting task 2 then finishes it.
    The cooperative permit and the task-table return are separate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Late
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

structure Notification (p : Schema.Program) (f : Func) (g : Start) (v : Table) (q : Start) : Prop where
  parent : v.tasks.read 1 = some (.live 10 (Detach.resume p g 1))
  loaded : (store (Detach.resume p g 1)).locals[46]? = some (EchoCounter.word 1)
  counter : Again.Count v 1
  child : v.tasks.read 2 = some (.live 14 q)
  pending : ∀ name, Retire.project name v = none
  target : Wake.exit p q = some (1,fun _ => none)
  posted : ∀ codes, Wake.deliver p q codes {id := 1} = some {id := 1,permit := true}
  response : (full p f).dispatch q = .ret Raw.Full.unit
  fired : Tasks.Fire (full p f) v 2 14 ((full p f).dispatch q) (.running (Park.finished v))
  returned : (Park.finished v).tasks.read 2 = some (.done 14 Raw.Full.unit)
  parentKept : (Park.finished v).tasks.read 1 = some (.live 10 (Detach.resume p g 1))
  cellsKept : (Park.finished v).cells = v.cells

variable {p : Schema.Program} {f decl : Func} {s : Chain} {z child w g q : Start}
    {body : EchoStart.Body} {t : Store} {bs : List UInt8} {r : Table} {name : Nat → Nat}

/-- The load and the final worker return update different task entries.
    The worker no longer changes the value that the parent will read. -/
theorem commute (p : Schema.Program) (g : Start) (r : Table) :
    Park.finished (polled p g r 2) = polled p g (Park.finished r) 3 := by
  change Park.finished (Detach.result r p g 1) = Detach.result (Park.finished r) p g 1
  simp only [Park.finished,Detach.result,EchoCounter.after,Tasks.Pool.resume,Tasks.Pool.replaceCell,
    Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

theorem cleanup (h : Waiting p f z g r 2) (reg : Retire.Resident p r)
    (notify : Notification p f g (polled p g r 2) q)
    (frame : (Detach.resume p g 1).aux = fixed) (different : name 1 ≠ name 2) :
    Retire.Cleared p name (Park.finished (polled p g r 2)) (Detach.resume p g 1) := by
  have live : r.tasks.read 2 = some (.live 14 q) := notify.child
  have go : Choices.Chosen (full p f) r 2 (.running (Park.finished r)) := by
    refine ⟨_,_,live,?_⟩
    rw [notify.response]
    exact .finish (by decide)
  have resident := Retire.advance h reg go
  obtain ⟨_,eq,done⟩ := h.worker go
  cases eq
  rw [commute]
  exact Retire.cleanup done resident frame different

theorem afterAdd (cert : Detach.Checked p f s z child g)
    (served : Serving p z child w decl body t) :
    let q := WorkerTurn.continuation w body t 35 (EchoCounter.word 0)
    ∃ r, Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
      Waiting p f z g r 2 ∧ Retire.Resident p r ∧ Notification p f g (polled p g r 2) q := by
  intro q
  let m := full p f
  let start := Detach.granted s z child
  let entered := start.resume 2 14 w
  let inc := WorkerTurn.continuation w body t
  let r := EchoCounter.after entered 2 14 2 3 .service inc 0
  let v := polled p g r 2
  obtain ⟨hit,h0⟩ := waiting cert served.initial
  have atStart : start.tasks.read 2 = some (.live 14 child) := rfl
  have hand : m.dispatch child = .next w := Detach.handoff served.handoff served.enter
  have enter : Tasks.Fire m start 2 14 (m.dispatch child) (.running entered) := by
    rw [hand]
    exact .next
  have first : Choices.Chosen m start 2 (.running entered) := ⟨_,_,atStart,enter⟩
  have reg := Retire.advance h0 (Retire.initial cert.spawn.setup z child) first
  obtain ⟨_,eq,h1⟩ := h0.worker first
  cases eq
  have forward : m.dispatch w = work p w := Detach.forward served.handoff
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := served.handoff.controls
  have tick : w.ctrl.ticks = 1 := by rw [entry]; rfl
  have actual : m.dispatch w = .atomic 2 3 (EchoCounter.op .service inc) := by
    simp only [forward,work,tick,show (1 == (20 : Nat)) = false by rfl,Bool.false_eq_true,if_false]
    exact served.fired
  have active : entered.tasks.read 2 = some (.live 14 w) := rfl
  have add : Tasks.Fire m entered 2 14 (m.dispatch w) (.running r) := by
    rw [actual]
    exact (EchoCounter.transition (m := m) (r := entered) rfl h1.count).mpr rfl
  have second : Choices.Chosen m entered 2 (.running r) := ⟨_,_,active,add⟩
  have typed := Retire.advance h1 reg second
  obtain ⟨_,same,h2⟩ := h1.worker second
  cases same
  have parent : v.tasks.read 1 = some (.live 10 (Detach.resume p g 1)) := h2.poll.2.1
  have live : v.tasks.read 2 = some (.live 14 q) := rfl
  obtain ⟨target,reply,posted⟩ := served.notify (f := f) 0 (by decide)
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  refine ⟨r,.step (.step hit (.schedule atStart enter)) (.schedule active add),h2,typed,
    parent,(pending.installed 1).2.1,rfl,live,?_,target,?_,reply,?_,rfl,parent,rfl⟩
  · intro name
    change Retire.project name v = none
    simp [Retire.project,parent,live,guard]
  · exact fun codes => (posted codes (.test (EchoCounter.word 1) false) 1).1
  · rw [reply]
    exact .finish (by decide)

theorem fromBytes (parent : Detach.check bs = some (p,f,s,z,child,g))
    (job : serviceCheck bs = some (p,s,z,child)) (different : name 1 ≠ name 2) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ r q, Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
      Waiting p f z g r 2 ∧
      let v := polled p g r 2
      Notification p f g v q ∧
      Tasks.Reachable (full p f) (.running s.firstPool) (.running (Park.finished v)) ∧
      (Detach.resume p g 1).aux = fixed ∧
      Retire.Cleared p name (Park.finished v) (Detach.resume p g 1) := by
  obtain ⟨unique,cert⟩ := Detach.fromBytes parent
  obtain ⟨_,_,w,decl,b,t,served⟩ := serviceFromBytes job
  obtain ⟨r,reach,h,reg,notify⟩ := afterAdd cert served
  obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
  have frame : (Detach.resume p g 1).aux = fixed := pending.frame
  obtain ⟨_,_,found,fire⟩ := (h.poll.1 _).mpr rfl
  exact ⟨unique,r,_,reach,h,notify,.step (.step reach (.schedule found fire))
    (.schedule notify.child notify.fired),frame,cleanup h reg notify frame different⟩

#print axioms commute
#print axioms cleanup
#print axioms afterAdd
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Late
