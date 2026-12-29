import HostCellBufferAction

/-! Reconnect the no-frame branch to the two reachable worker orders.
    Replace only the local tape at that boundary. For an incomplete
    prefix every relational firing of the second worker turn faults. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

def Both (p : Schema.Program) (z child w : Start) (a : Table) :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := Positive.withTape w tape
    let r := a.resume 2 14 worker
    0 < (WorkerTurn.first worker).status → Positive.used worker < 4096 →
    10 ∉ Positive.prefixBytes worker →
    ∃ f b frame inner code t q,
      Child.Dispatch p f b (Positive.withTape z tape) root.budget cells 1 0
        (Positive.withTape child tape) worker ∧
      Positive.Read worker t ∧ Positive.Entry p worker b frame inner code t q ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker b t)
      Decision.Response p b worker r u ∧
      (∀ out, Choices.Chosen (machine p) r 2 out ↔ out = .running u) ∧
      (∀ d, Tasks.Selection.select (machine p) r 2 d = some u) ∧
      Ending p worker b inner t q ∧
      (∀ out, Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit) ∧
      ∀ d, Tasks.Selection.Permitted (machine p) u 2 d → Tasks.Selection.select (machine p) u 2 d = none

variable {p : Schema.Program} {s : Chain} {bs : List UInt8} {z child w : Start} {a : Table}
    {f : Func} {b : EchoStart.Body} {loc : Span}

theorem localRun (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (verified : EchoFrameInput.verified bs = true) (parserOK : Parser.check p = true)
    (ok : check p = true) (handoff : EchoHandoff.verify p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f b loc)
    (found : a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩) :
    Both p z child w a := by
  obtain ⟨_,_,_,b',_,_,_,point⟩ := EchoHandoff.verified handoff
  cases Option.some.inj (worker.receive.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := WorkerTurn.readback b
  rw [sameCode,WorkerTurn.readback] at sameBody
  cases sameBody
  intro tape x r positive short missing
  have updated := Positive.replay d tape
  have slot : r.tasks.read 2 = some (.live 14 x) := rfl
  obtain ⟨code,t,q,read,entry,answer,turn,select,chosen,_⟩ :=
    Positive.workerAction point updated handoff positive slot grant (action p)
  let u := r.resume 2 14 (WorkerTurn.opened x b t)
  have here : u.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := found
  obtain ⟨ended,fired⟩ :=
    classified point same verified parserOK ok updated read entry short missing here
  have blocked (out) : Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit :=
    (chosen out).trans (fired out)
  refine ⟨_,_,_,_,_,_,_,updated,read,entry,answer,turn,select,ended,blocked,?_⟩
  intro choice permitted
  cases step : Tasks.Selection.select (machine p) u 2 choice with
  | none => rfl
  | some y =>
    have moved := Tasks.Selection.selected_iff.mp ⟨choice,permitted,step⟩
    exact (nomatch (blocked (.running y)).mp moved)

private theorem append {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem fromBytes (inspected : Decision.inspect bs = some (p,s))
    (verified : EchoFrameInput.verified bs = true) (parserOK : Parser.check p = true)
    (ok : check p = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming s grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (machine p) (.running s.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧ Both p z child w a := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,accept,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  have arrived := (Accept.scheduled (o := grant) input fn rfl rfl).approach
  have registered := (Mutex.contents s grant (Mutex.joined arrived.joined)).2.1
  obtain ⟨before,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted (Positive.handle p (action p))
  refine ⟨same,launch,z,child,w,accept,?_⟩
  intro r left right
  refine ⟨rfl,rfl,fun a either => ⟨?_,?_,localRun same verified parserOK ok checked.handoff
    d worker ?_⟩⟩
  · rcases either with rfl|rfl
    · exact append before (Choices.reachable rows .childFirst).1
    · exact append before (Choices.reachable rows .together).1
  · rcases either with rfl|rfl <;> rfl
  · rcases either with rfl|rfl <;> exact registered

#print axioms localRun
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
