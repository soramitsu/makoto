import HostCellPrefixEnd

/-! The first and second worker choices may occur in different
    scheduler tables. Only the callback branch needs the statistics
    cell. The continuation and its two dispatches depend solely on
    the checked worker state and its local tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def Steps (p : Schema.Program) (w v : Start) :=
  (∀ (a : Table) out, Choices.Chosen (machine p) (a.resume 2 14 w) 2 out ↔
    out = .running ((a.resume 2 14 w).resume 2 14 v)) ∧
  (∀ (a : Table), a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
    ∀ out, Choices.Chosen (machine p) (a.resume 2 14 v) 2 out ↔ out = .fault .limit)

def Result (p : Schema.Program) (f : Func) (w : Start) (body : EchoStart.Body) : Prop :=
  ∃ frame sender inner code t q, let v := WorkerTurn.opened w body t
    Positive.Read w t ∧ Positive.Entry p w body frame inner code t q ∧
    Ending p f sender w body inner t q ∧
    (machine p).dispatch w = .next v ∧ (machine p).dispatch v = action p q ∧ Steps p w v

variable {p : Schema.Program} {f frame sender : Func} {w v z child : Start} {t : Store}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {q : Positive.Suspended}
    {bs : List UInt8} {chain : Chain} {next : Span} {sp : EchoFrameCall.Spans} {a : Table}


theorem steps (begin : (machine p).dispatch w = .next v)
    (again : (machine p).dispatch v = action p q) (fault : Faults p q) :
    Steps p w v := by
  constructor
  · intro a out
    have active : (a.resume 2 14 w).tasks.read 2 = some (.live 14 w) := rfl
    constructor
    · rintro ⟨_,_,found,fire⟩
      rw [active] at found
      cases found
      rw [begin] at fire
      cases fire; rfl
    · rintro rfl
      exact ⟨_,_,active,by rw [begin]; exact .next⟩
  · intro a cell out
    have active : (a.resume 2 14 v).tasks.read 2 = some (.live 14 v) := rfl
    rw [← fault (a.resume 2 14 v) cell out]
    constructor
    · rintro ⟨_,_,found,fire⟩
      rw [active] at found
      cases found
      rw [again] at fire
      exact fire
    · intro fire
      exact ⟨_,_,active,by rw [again]; exact fire⟩

theorem result (inspected : Decision.inspect bs = some (p,chain)) (ok : verified p = true)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f body next) (positive : 0 < (WorkerTurn.first w).status) :
    Result p f w body := by
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,_,_,b,_,_,_,point⟩ := EchoHandoff.verified checked.handoff
  cases Option.some.inj (worker.receive.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := WorkerTurn.readback body
  rw [sameCode,WorkerTurn.readback] at sameBody
  cases sameBody
  obtain ⟨_,code,path⟩ := Positive.target point
  obtain ⟨t,receive,read⟩ := WorkerTurn.positive d point checked.handoff positive
  have entry := Positive.layout point d path read
  obtain ⟨done,fault⟩ := ending inspected ok point d read entry
  have start : (machine p).dispatch w = .next (WorkerTurn.opened w body t) := by
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
    have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
    rw [machine,Positive.host,Choices.forward d]
    simp [Positive.handle,WorkerTurn.handle,tick,WorkerTurn.continued receive]
  have next := Positive.issued (o := grant) (parse := action p) point d checked.handoff path read
  exact ⟨_,_,_,code,t,_,read,entry,done,start,next,steps start next fault⟩

theorem localRun (inspected : Decision.inspect bs = some (p,chain)) (ok : verified p = true)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f body next) (positive : 0 < (WorkerTurn.first w).status) :
    ∃ v, (∀ (a : Table) out, Choices.Chosen (machine p) (a.resume 2 14 w) 2 out ↔
      out = .running ((a.resume 2 14 w).resume 2 14 v)) ∧
      (∀ (a : Table), a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
        ∀ out, Choices.Chosen (machine p) (a.resume 2 14 v) 2 out ↔ out = .fault .limit) := by
  obtain ⟨_,_,_,_,t,_,_,_,_,_,_,both⟩ := result inspected ok d worker positive
  exact ⟨WorkerTurn.opened w body t,both⟩

theorem prefixMove (inspected : Decision.inspect bs = some (p,chain)) (ok : verified p = true)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f body next) (positive : 0 < (WorkerTurn.first w).status) :
    ∃ v, Positive.handle p (action p) w = .next v ∧ v.ctrl.ticks = 22 ∧
      v.ctrl.live.fid = 7 ∧ v.aux = Child.rights cells.mu cells.atom ∧
      (∀ (a : Table), a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
        ∀ out, Choices.Chosen (machine p) (a.resume 2 14 v) 2 out ↔ out = .fault .limit) := by
  obtain ⟨_,_,_,_,t,_,_,_,_,start,_,both⟩ := result inspected ok d worker positive
  rw [machine,Positive.host,Choices.forward d] at start
  exact ⟨WorkerTurn.opened w body t,start,rfl,rfl,d.held.2,both.2⟩

#print axioms prefixMove
#print axioms steps
#print axioms result
#print axioms localRun
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
