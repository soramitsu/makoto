import HostCellWorkerTail

/-! Data execution matching the return window. The local store handed
    back by the worker retains the saved caller's input and accounts for
    the callee's retired identities. No wake is emitted for parent zero. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}
  {t : Store} {x : Int} {sp : Span}

def scalarOps : Ops := [(53,EchoClose.keep 35 36,{}),(54,EchoClose.test,{})]

def noSignal (m : Mem) : Option Mem :=
  match (HostLive.Machine.engine emptyObs).branch m (.Copy 37) with
  | .ok ⟨v,a,none⟩ => if matchesAdvice a {condition := false} then some v else none
  | _ => none

def returned (w : Start) (t : Store) (x : Int) : Store :=
  EchoClose.last t (second w).status x 0

def memory (w : Start) (t : Store) (v : Store) : Mem :=
  {(closed w t) with calls := HostLive.Machine.put w.data.host.calls v}

theorem localTail (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p g b sp) (close : EchoClose.Bundle p g loc b.code sites)
    (h : EchoClose.Live t 1 0) (range : Raw.Data.inRange .U64 x = true) :
    let k := continuation w b t 35 (EchoCounter.word x)
    let m := memory w t (returned w t x)
    Raw.Full.assign (closed w t).calls.live.store ⟨35,[]⟩ (EchoCounter.word x) =
      some k.data.host.calls.live.store ∧
    perform p scalarOps k.data.host = some m ∧ noSignal m = some m := by
  intro k m
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨close.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have ops := h.steps (w := (afterRead w t).world) close.shape
    (w.data.host.tape 1 (EchoClose.net 1)).property range
  refine ⟨ops.storeOld,?_,?_⟩
  · refine runs (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.copyOld)
      (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.compare) (.done _)))
  · have branch : Raw.Full.branch (returned w t x) (.Copy 37) =
        .ok {data := returned w t x,advice := {condition := false}} := ops.condition
    simp only [noSignal,m,memory,HostLive.Machine.engine,HostLive.Machine.put,
      Calls.branch,Calls.moved,require,bind,Except.bind,branch,HostLive.Machine.ordinary]
    rfl

def up : Calls.Act := ⟨14,Child.scalars 1 0,[],[],none⟩

def restored (w : Start) (t : Store) (x : Int) : Mem :=
  {(closed w t) with calls := ⟨{up with store := {up.store with
    retired := (returned w t x).retired ++ up.store.retired}},w.data.host.calls.input,[],2⟩}

theorem reply (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (close : EchoClose.Bundle p g loc b.code sites) (h : EchoClose.Live t 1 0) (x : Int) :
    HostLive.Machine.perform p (memory w t (returned w t x)) (.Return none) =
      .ok {data := restored w t x} := by
  have popped := close.answer h.free (second w).status x 0 up [] 1 w.data.host.calls.input
  have eq : (memory w t (returned w t x)).calls =
      ⟨⟨7,returned w t x,[],[],none⟩,w.data.host.calls.input,[up],1⟩ := by
    simp only [memory,HostLive.Machine.put,d.service,d.suspended,d.caller,d.space]
    rfl
  change Calls.answer p ⟨⟨7,returned w t x,[],[],none⟩,w.data.host.calls.input,[up],1⟩
    (returned w t x) Raw.Full.unit = _ at popped
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,
    if_false,Calls.perform,eq,close.worker,must,bind,Except.bind,require,pure,Except.pure,
    Calls.touched,List.all_nil,if_true,popped,HostLive.Machine.ordinary]
  rfl

theorem answer (worker : EchoStart.Worker p g b sp) (w : Start) (t : Store) (x : Int) :
    HostLive.Machine.perform p (restored w t x) (.Return none) =
      .ok {data := restored w t x,result := some Raw.Full.unit} ∧
    Calls.finish p (restored w t x).calls Raw.Full.unit = true := by
  obtain ⟨f,_,_,_,_,idx,_,contract,_⟩ := EchoClosure.forward
    (m := cells.mu) (a := cells.atom) worker.closure rfl rfl 1 0
  simp only [Closure.contract,Closure.parameters,Bool.and_eq_true,decide_eq_true_eq] at contract
  have ret : f.ret = .Unit := contract.1.1.1.1.1.1.1.1.2
  constructor
  · simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
      Calls.perform,restored,up,idx,must,bind,Except.bind,require,pure,Except.pure,Calls.answer]
    rfl
  · have free : Calls.seen [] 0 (Child.scalars 1 0).locals = [] := by
      simp [Calls.seen,Child.scalars,number,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
    simp [Calls.finish,restored,up,idx,ret,free]
    exact ⟨by simp [Raw.Full.unit,Raw.Full.Value.live,Raw.Full.Value.every,filled],rfl⟩

#print axioms localTail
#print axioms reply
#print axioms answer
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
