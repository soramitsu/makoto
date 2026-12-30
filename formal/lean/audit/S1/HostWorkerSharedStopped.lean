import HostWorkerSharedTypes

/-! Follow the six data operations ending at the nonpositive branch.
    Equality of the checked run selects this actual store, including
    the ordinary temporaries preceding the call to close. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open EchoReceive (localType)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

open WorkerTurn (perform install runs)

theorem stoppedTrace {s : Store} {bs : Host.Bytes} {m : Calls.State}
    (worker : EchoStart.Worker p g body sp) (tested : statusTypes p = true)
    (who : EchoReceive.Caller p g m) (input : EchoReceive.InputsOK s x bs 0)
    (ht : typed p g (EchoReceive.space s 0) = true) (size : bs.length = 4096)
    (env : Effects.World) (tape : Machine.Tape emptyObs)
    (no : (tape 0 (EchoReceive.site x bs 0)).val.status ≤ 0) :
    let a := EchoReceive.site x bs 0
    ∃ t, EchoReceive.Trace p (EchoReceive.path sp true) ⟨Machine.put m s,env,tape⟩
      ⟨Machine.put m t,Host.charge a.call.op env,Machine.tail tape⟩ ∧ typed p g t = true := by
  intro a
  let r := (tape 0 a).val
  let out := HostLive.write (EchoReceive.space s 0) 11 (some 4)
    (EchoReceive.output x bs 0 r)
  let copy := EchoReceive.put out 12 (number r.status .I64)
  let flag := EchoReceive.put copy 13 (bit (decide (r.status ≤ 0)))
  obtain ⟨host,done,_⟩ := EchoReceive.receive who input
    env tape
  have before : EchoReceive.Free out :=
    EchoReceive.freeAfter (input.toFree.put 10 (EchoReceive.numberFree ..)) done
  have afterCopy : EchoReceive.Free copy := before.put 12 (EchoReceive.numberFree ..)
  have read : out.locals[11]? = some (number r.status .I64) := done.status
  have copied : copy.locals[12]? = some (number r.status .I64) :=
    EchoReceive.putAt before (by decide) _
  have stop : flag.locals[13]? = some (bit true) := by
    have eq : decide (r.status ≤ 0) = true := decide_eq_true no
    exact (EchoReceive.putAt afterCopy (by decide : 13 ≤ 16) _).trans (by rw [eq])
  have trace : EchoReceive.Trace p (EchoReceive.path sp true)
      ⟨Machine.put m s,env,tape⟩
      ⟨Machine.put m flag,Host.charge a.call.op env,Machine.tail tape⟩ :=
    .step (EchoReceive.ordinary who rfl (EchoReceive.makeSpace g input)) <|
    .step host <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.copyStatus g before read)) <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.test g afterCopy copied)) <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.choose g stop [⟨.Break 0,15,sp⟩] [])) <|
    .step (EchoReceive.ordinary who rfl
      (show Raw.Full.perform g flag (.Break 0) = .ok {data := flag} from rfl)) (.done _)
  exact ⟨flag,trace,statusStore worker tested ht size done⟩

theorem receivedStore [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp) (tested : statusTypes p = true)
    (input : EchoStart.Round (EchoStart.initialized x y) x (EchoStart.bytes 4096) 0 0)
    (waiter : y = 0 ∨ y = 1) (no : (reply w x).status ≤ 0) :
    ∃ t, perform p (EchoStart.roundOps body.loop.breakSpan 0 ++ EchoReceive.path sp true)
      (prior w body x y).data.host = some (after w x t) ∧ typed p g t = true := by
  have id : w.data.host.calls.live.fid = 7 := by rw [call.carried.service]
  have views : w.data.host.calls.live.views = [] := by rw [call.carried.service]
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨worker.receive.worker,id,views,worker.receive.types⟩
  obtain ⟨first,ready,_⟩ := EchoStart.enter (w := w.data.host.world) (rs := w.data.host.tape)
    who worker.writable input (by decide) body.loop.breakSpan
  obtain ⟨t,trace,shape⟩ := stoppedTrace worker tested who ready.toInputsOK
    (inputTypes worker input.signed waiter) List.length_replicate
    w.data.host.world w.data.host.tape no
  exact ⟨t,runs (EchoStart.follow first trace),shape⟩

theorem typedAtBreak [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 11 ≤ b.steps)
    (no : (reply w x).status ≤ 0)
    (hit : receive p b q = some (true,closing w body x t)) : typed p g t = true := by
  obtain ⟨beginAt,input⟩ := enter call worker pos waiter room
  obtain ⟨s,run,good⟩ := receivedStore call worker tested input waiter no
  have done : decide ((reply (prior w body x y) x).status ≤ 0) = true := decide_eq_true no
  simp only [receive,beginAt,Option.bind_eq_bind,Option.bind_some,done,if_true,run,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨c,_,_,eq⟩ := hit
  have same : s = t := congrArg store eq
  exact same ▸ good

#print axioms stoppedTrace
#print axioms receivedStore
#print axioms typedAtBreak
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
