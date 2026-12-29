import HostCellFiniteWakeControl

/-! Read the actual parent operand of task_unpark after a true branch.
    Restoring the closure keeps the retired identities of the worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}
  {t : Store} {x : Int} {sp : Span}

def signal (m : Mem) : Option Mem :=
  match (HostLive.Machine.engine emptyObs).branch m (.Copy 37) with
  | .ok ⟨v,a,none⟩ => if matchesAdvice a {condition := true} then some v else none
  | _ => none

def resultStore (w : Start) (t : Store) (x : Int) : Store :=
  EchoClose.last t (second w).status x 1

def target (p : Schema.Program) (c : WorkerTurn.Config) (m : Mem) : Option Nat := do
  let .block win :: _ := c.live.stack | none
  let some (⟨.Call none (.Fn 38) [.Value (.Copy 3)] [],56,_⟩,_) := Raw.machine.fetch win | none
  guard ((p.fns[38]?).any EchoClose.unpark)
  let some (.node (.number i .U64) [],_) := readOperand m.calls.live.store (.Copy 3) | none
  guard (Raw.Data.inRange .U64 i && decide (0 < i))
  return i.toNat

theorem localTail (d : Child.Dispatch p g b z budget cells 1 1 child w)
    (worker : EchoStart.Worker p g b sp) (close : EchoClose.Bundle p g loc b.code sites)
    (h : EchoClose.Live t 1 1) (range : Raw.Data.inRange .U64 x = true) :
    let k := continuation w b t 35 (EchoCounter.word x)
    let m := memory w t (resultStore w t x)
    Raw.Full.assign (closed w t).calls.live.store ⟨35,[]⟩ (EchoCounter.word x) =
      some k.data.host.calls.live.store ∧
    perform p scalarOps k.data.host = some m ∧ signal m = some m ∧
    target p (atSignal w b loc) m = some 1 := by
  intro k m
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨close.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have ops := h.steps (w := (afterRead w t).world) close.shape
    (w.data.host.tape 1 (EchoClose.net 1)).property range
  refine ⟨ops.storeOld,?_,?_,?_⟩
  · refine runs (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.copyOld)
      (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.compare) (.done _)))
  · have branch : Raw.Full.branch (resultStore w t x) (.Copy 37) =
        .ok {data := resultStore w t x,advice := {condition := true}} := ops.condition
    simp only [signal,m,memory,HostLive.Machine.engine,HostLive.Machine.put,
      Calls.branch,Calls.moved,require,bind,Except.bind,branch,HostLive.Machine.ordinary]
    rfl
  · obtain ⟨task,idx,ok⟩ := close.signal
    have read : readOperand m.calls.live.store (.Copy 3) =
        some (EchoCounter.word 1,m.calls.live.store) := ops.supplied
    simp only [target,atSignal,EchoStart.cursor,EchoClose.taken,Raw.machine,
      EchoClose.notify,idx,Option.any_some,ok,read]
    rfl

def suspended : Calls.Act := ⟨14,Child.scalars 1 1,[],[],none⟩

def resumed (w : Start) (t : Store) (x : Int) : Mem :=
  {(closed w t) with calls := ⟨{suspended with store := {suspended.store with
    retired := (resultStore w t x).retired ++ suspended.store.retired}},w.data.host.calls.input,[],2⟩}

theorem pop (d : Child.Dispatch p g b z budget cells 1 1 child w)
    (close : EchoClose.Bundle p g loc b.code sites) (h : EchoClose.Live t 1 1) (x : Int) :
    HostLive.Machine.perform p (memory w t (resultStore w t x)) (.Return none) =
      .ok {data := resumed w t x} := by
  have popped := close.answer h.free (second w).status x 1 suspended [] 1 w.data.host.calls.input
  have eq : (memory w t (resultStore w t x)).calls =
      ⟨⟨7,resultStore w t x,[],[],none⟩,w.data.host.calls.input,[suspended],1⟩ := by
    simp only [memory,HostLive.Machine.put,d.service,d.suspended,d.caller,d.space]
    rfl
  change Calls.answer p ⟨⟨7,resultStore w t x,[],[],none⟩,w.data.host.calls.input,[suspended],1⟩
    (resultStore w t x) Raw.Full.unit = _ at popped
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,
    if_false,Calls.perform,eq,close.worker,must,bind,Except.bind,require,pure,Except.pure,
    Calls.touched,List.all_nil,if_true,popped,HostLive.Machine.ordinary]
  rfl

theorem finished (worker : EchoStart.Worker p g b sp) (w : Start) (t : Store) (x : Int) :
    HostLive.Machine.perform p (resumed w t x) (.Return none) =
      .ok {data := resumed w t x,result := some Raw.Full.unit} ∧
    Calls.finish p (resumed w t x).calls Raw.Full.unit = true := by
  obtain ⟨f,_,_,_,_,idx,_,contract,_⟩ := EchoClosure.forward
    (m := cells.mu) (a := cells.atom) worker.closure rfl rfl 1 1
  simp only [Closure.contract,Closure.parameters,Bool.and_eq_true,decide_eq_true_eq] at contract
  have ret : f.ret = .Unit := contract.1.1.1.1.1.1.1.1.2
  constructor
  · simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
      Calls.perform,resumed,suspended,idx,must,bind,Except.bind,require,pure,Except.pure,Calls.answer]
    rfl
  · have free : Calls.seen [] 0 (Child.scalars 1 1).locals = [] := by
      simp [Calls.seen,Child.scalars,number,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
    simp [Calls.finish,resumed,suspended,idx,ret,free]
    exact ⟨by simp [Raw.Full.unit,Raw.Full.Value.live,Raw.Full.Value.every,filled],rfl⟩

#print axioms localTail
#print axioms pop
#print axioms finished
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
