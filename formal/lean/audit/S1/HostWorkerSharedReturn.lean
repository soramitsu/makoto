import HostWorkerSharedProgram

/-! Return data flow from the counter reply to the caller, at the
    original dispatch depth. Preserve the outstanding host context. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform runs matchesAdvice Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

variable {old : Int}

def finalStore (w : Start) (t : Store) (x y old : Int) :=
  EchoClose.last t (second w x).status old y

def returned (w : Start) (t : Store) (x y old : Int) : Mem :=
  {(closed w x t) with calls := HostLive.Machine.put w.data.host.calls (finalStore w t x y old)}

def up (x y : Int) : Calls.Act := ⟨14,Child.scalars x y,[],[],none⟩

def restored (w : Start) (t : Store) (b : Raw.Budget) (x y old : Int) : Mem :=
  let a := up x y
  {(closed w x t) with calls := ⟨{a with store := {a.store with
    retired := (finalStore w t x y old).retired ++ a.store.retired}},
    w.data.host.calls.input,[],b.depth-2+1⟩}

theorem pop [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (old : Int) :
    HostLive.Machine.perform p (returned w t x y old) (.Return none) =
      .ok {data := restored w t b x y old} := by
  have d := call.carried
  have popped := sites.answer live.free (second w x).status old y (up x y) [] (b.depth-2)
    w.data.host.calls.input
  have eq : (returned w t x y old).calls =
      ⟨⟨7,finalStore w t x y old,[],[],none⟩,w.data.host.calls.input,[up x y],b.depth-2⟩ := by
    simp only [returned,HostLive.Machine.put,d.service,d.suspended,d.caller,d.space]
    rfl
  change Calls.answer p ⟨⟨7,finalStore w t x y old,[],[],none⟩,
    w.data.host.calls.input,[up x y],b.depth-2⟩ (finalStore w t x y old) Raw.Full.unit = _ at popped
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,
    if_false,Calls.perform,eq,sites.worker,must,bind,Except.bind,require,pure,Except.pure,
    Calls.touched,List.all_nil,if_true,popped,HostLive.Machine.ordinary]
  rfl

theorem answer (worker : EchoStart.Worker p g body sp) (w : Start) (t : Store)
    (b : Raw.Budget) (x y old : Int) :
    HostLive.Machine.perform p (restored w t b x y old) (.Return none) =
      .ok {data := restored w t b x y old,result := some Raw.Full.unit} ∧
    Calls.finish p (restored w t b x y old).calls Raw.Full.unit = true := by
  obtain ⟨h,_,_,_,_,idx,_,contract,_⟩ := EchoClosure.forward
    (m := duo.mu) (a := duo.atom) worker.closure rfl rfl x y
  simp only [Closure.contract,Closure.parameters,Bool.and_eq_true,decide_eq_true_eq] at contract
  have ret : h.ret = .Unit := contract.1.1.1.1.1.1.1.1.2
  constructor
  · simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
      Calls.perform,restored,up,idx,must,bind,Except.bind,require,pure,Except.pure,Calls.answer]
    rfl
  · have free : Calls.seen [] 0 (Child.scalars x y).locals = [] := by
      simp [Calls.seen,Child.scalars,number,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
    simp [Calls.finish,restored,up,idx,ret,free]
    exact ⟨by simp [Raw.Full.unit,Raw.Full.Value.live,Raw.Full.Value.every,filled],rfl⟩

theorem finished [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (old : Int) : WorkerTurn.finishData p (returned w t x y old) = true := by
  have ret := answer worker w t b x y old
  simp only [WorkerTurn.finishData,pop call sites live old,ret.1,ret.2]
  rfl

#print axioms pop
#print axioms answer
#print axioms finished
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
