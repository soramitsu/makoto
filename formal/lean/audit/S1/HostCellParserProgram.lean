import HostCellParserNested

/-! In each scheduler order, instantiate the positive receive continuation
    with the live frame interpreter. A second choice of the worker either
    resumes it at the actual caller or raises the budget fault. The tape is
    varied locally at the worker boundary, as in Positive.Continues. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

abbrev machine (p : Schema.Program) := Positive.host p grant (action p)

def Second (p : Schema.Program) (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (q : Positive.Suspended) (u : Table) : Prop :=
  ( (∃ c m, execute p q = some (.limit c m) ∧ Valid (context w b inner t) (returned w t) (.limit c m)) ∧
    (∀ out, Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit) ∧
    (∀ d, Tasks.Selection.select (machine p) u 2 d = none) ) ∨
  ∃ v, Restored w b inner t v ∧
    (∀ out, Choices.Chosen (machine p) u 2 out ↔ out = .running (u.resume 2 14 v)) ∧
    ∀ d, Tasks.Selection.select (machine p) u 2 d = some (u.resume 2 14 v)

def Paired (p : Schema.Program) (z child w : Start) (a : Table) : Prop :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := Positive.withTape w tape
    let r := a.resume 2 14 worker
    0 < (WorkerTurn.first worker).status →
    ∃ f b frame inner code t q,
      Child.Dispatch p f b (Positive.withTape z tape) root.budget cells 1 0
        (Positive.withTape child tape) worker ∧
      Positive.Read worker t ∧ Positive.Entry p worker b frame inner code t q ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker b t)
      Decision.Response p b worker r u ∧
      (∀ out, Choices.Chosen (machine p) r 2 out ↔ out = .running u) ∧
      (∀ d, Tasks.Selection.select (machine p) r 2 d = some u) ∧
      Second p worker b inner t q u

variable {p : Schema.Program} {bs : List UInt8} {s : Chain} {z child w : Start} {a : Table}

theorem paired (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : check p = true)
    (continuation : Positive.Continues p grant (action p) z child w a) :
    Paired p z child w a := by
  intro tape worker r positive
  obtain ⟨f,b,frame,inner,code,t,q,d,read,entry,start,one,select,choose,next⟩ :=
    continuation tape positive
  refine ⟨_,_,_,_,_,_,_,d,read,entry,start,one,select,?_⟩
  rcases resumes same ok localOK d read entry with ⟨stop,spent⟩|⟨v,back,live⟩
  · refine .inl ⟨spent,?_,?_⟩
    · intro out
      rw [machine,choose,stop]
      constructor
      · intro fired; cases fired; rfl
      · rintro rfl; exact .fault
    · intro choice
      rw [machine,next,stop]
      rfl
  · refine .inr ⟨v,live,?_,?_⟩
    · intro out
      rw [machine,choose,back]
      constructor
      · intro fired; cases fired; rfl
      · rintro rfl; exact .next
    · intro choice
      rw [machine,next,back]
      rfl

theorem fromBytes (inspected : Decision.inspect bs = some (p,s))
    (ok : EchoFrameInput.verified bs = true) (localOK : check p = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming s grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (Accept.back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (machine p) (.running s.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧ Paired p z child w a := by
  obtain ⟨same,launch,z,child,w,accept,left,right,both⟩ :=
    Positive.ordersFromBytes inspected (action p)
  refine ⟨same,launch,z,child,w,accept,left,right,fun a one => ?_⟩
  obtain ⟨reachable,live,more⟩ := both a one
  exact ⟨reachable,live,paired same ok localOK more⟩

#print axioms paired
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
