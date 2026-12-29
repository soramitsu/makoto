import HostCellWorkerStart

/-! Branch on the actual first read. The cursor pop at the empty arm
    is administrative. A break and a continued receive have different
    ticks, stacks and live slots. Both consume exactly one host reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame sender : Func} {z child w : Start}
  {b : EchoStart.Body} {sp : Span} {frameSp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

def dataSite := EchoReceive.site 1 (EchoStart.bytes 4096) 0

def first (q : Start) := (q.data.host.tape 0 dataSite).val

def receiveAt (lim : Raw.Budget) (y : Int) (p : Schema.Program) (w : Start) : Option (Bool × Start) := do
  let (q,b,sp) ← startAt lim y p w
  let done := decide ((first q).status ≤ 0)
  let trace := if done then EchoReceive.path sp true else EchoHandoff.path sp
  let m ← perform p (EchoStart.roundOps b.loop.breakSpan 0 ++ trace) q.data.host
  let choices := if done then (EchoReceive.path sp true).map fun (x : Nat × StmtKind × Raw.Advice) => x.2.2
    else EchoHandoff.choices sp
  let c ← EchoStart.run p lim choices q.ctrl
  return (done,install q c m)

abbrev receive := receiveAt root.budget 0

def afterRead (q : Start) (s : Store) : Mem :=
  ⟨HostLive.Machine.put q.data.host.calls s,
   Host.charge dataSite.call.op q.data.host.world,HostLive.Machine.tail q.data.host.tape⟩

def opened (q : Start) (b : EchoStart.Body) (s : Store) :=
  install q (EchoStart.cursor q.ctrl.saved 22 (b.inside 15)) (afterRead q s)

def stopped (q : Start) (b : EchoStart.Body) (s : Store) :=
  install q (EchoStart.cursor q.ctrl.saved 17 b.outside) (afterRead q s)

theorem positive (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (point : EchoHandoff.Bridge p g frame sender b sp frameSp inner)
    (ok : EchoHandoff.verify p = true) (yes : 0 < (first w).status) :
    ∃ t, receive p w = some (false,opened w b t) ∧
      EchoHandoff.Opened initial t 1 (EchoStart.bytes 4096) 0 1 (first w) := by
  obtain ⟨ready,input⟩ := startup d point.worker ok
  have id : w.data.host.calls.live.fid = 7 := by rw [d.service]
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  obtain ⟨_,_,t,trace,h⟩ := point.round id views input (by decide) (by decide)
    (by decide) w.data.host.world w.data.host.tape yes
  refine ⟨t,?_,h⟩
  have control := point.control (fuel := root.budget) (ticks := 11) w.ctrl.saved (by decide)
  have done : decide ((first (entered w b)).status ≤ 0) = false :=
    decide_eq_false (Int.not_le.mpr yes)
  have actual : perform p _ (entered w b).data.host = some (afterRead w t) := runs trace
  simp only [receive,receiveAt,ready,Option.bind_eq_bind,Option.bind_some,done,Bool.false_eq_true,if_false,actual]
  change (do
    let c ← EchoStart.run p root.budget (List.replicate 12 {}) (EchoStart.cursor w.ctrl.saved 11 (b.inside 4))
    return (false,install (entered w b) c (afterRead w t))) = _
  rw [control]
  rfl

theorem nonpositiveAt {lim : Raw.Budget} {y : Int}
    (depth : lim.depth = 3) (room : 17 ≤ lim.steps)
    (d : Child.Dispatch p g b z lim cells 1 y child w)
    (point : EchoHandoff.Bridge p g frame sender b sp frameSp inner)
    (ok : EchoHandoff.verify p = true) (no : (first w).status ≤ 0) :
    ∃ t, receiveAt lim y p w = some (true,stopped w b t) ∧
      EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 y := by
  obtain ⟨ready,input⟩ := startupAt depth (by omega) d point.worker ok
  have id : w.data.host.calls.live.fid = 7 := by rw [d.service]
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  obtain ⟨_,_,t,trace,h,closing⟩ := point.nonpositive id views input (by rfl) (by rfl)
    (by decide) (by decide) w.data.host.world w.data.host.tape no
  refine ⟨t,?_,h,closing.socket.trans input.socket,input.signed,closing.parent.trans rfl,
    closing.open33,closing.tickets,by rw [closing.width]; exact Nat.lt_succ_self 37,closing.free.owners⟩
  have control := point.exitControl (fuel := lim) (ticks := 11) w.ctrl.saved (by omega)
  have done : decide ((first (enteredAt y w b)).status ≤ 0) = true := decide_eq_true no
  have actual : perform p _ (enteredAt y w b).data.host = some (afterRead w t) := runs trace
  simp only [receiveAt,ready,Option.bind_eq_bind,Option.bind_some,done,if_true,actual]
  change (do
    let c ← EchoStart.run p lim ((EchoReceive.path sp true).map fun (x : Nat × StmtKind × Raw.Advice) => x.2.2)
      (EchoStart.cursor w.ctrl.saved 11 (b.inside 4))
    return (true,install (enteredAt y w b) c (afterRead w t))) = _
  rw [control]
  rfl

theorem nonpositive (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (point : EchoHandoff.Bridge p g frame sender b sp frameSp inner)
    (ok : EchoHandoff.verify p = true) (no : (first w).status ≤ 0) :
    ∃ t, receive p w = some (true,stopped w b t) ∧
      EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 0 :=
  nonpositiveAt rfl (by decide) d point ok no

#print axioms nonpositiveAt
#print axioms positive
#print axioms nonpositive
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
