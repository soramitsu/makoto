import HostCellCompleteEntry

/-! Supply the actual sender activation to a continuation. The first
    worker turn consumes one local reply, the second starts the parser
    and either reaches the sender or exhausts its original allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def invoke (p : Schema.Program) (serve : Positive.Parser) (v : Start) : Act :=
  match ((store v).locals[22]?).bind Calls.word with
  | none => .fault .invalid
  | some len =>
    if len = 0 ∨ len = EchoBuffer.overflow then .next v else
    match p.fns[7]? with
    | none => .fault .invalid
    | some f =>
      match run p f 9 v.ctrl v.data.host with
      | some (.cutoff ..) => .fault .limit
      | some (.done c m) => serve (Positive.park v c m)
      | none => .fault .invalid

def action (p : Schema.Program) (serve : Positive.Parser) (q : Positive.Suspended) : Act :=
  match Parser.action p q with
  | .next v => invoke p serve v
  | a => a

abbrev machine (p : Schema.Program) (serve : Positive.Parser) :=
  Positive.host p grant (action p serve)

def Limited (p : Schema.Program) (f : Func) (w : Start) (b : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q : Positive.Suspended) : Prop :=
  (∃ c m, Parser.execute p q = some (.limit c m) ∧
    Parser.Valid (Parser.context w b inner t) (Parser.returned w t) (.limit c m)) ∨
  ∃ v c m, Parser.action p q = .next v ∧ Parser.Restored w b inner t v ∧
    run p f 9 v.ctrl v.data.host = some (.cutoff c m) ∧ Limit v.ctrl v.data.host c m

def SentTo (p : Schema.Program) (f sender : Func) (w : Start) (b : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q r : Positive.Suspended) : Prop :=
  ∃ frame next sp v code s, EchoHandoff.Bridge p f frame sender b next sp inner ∧
    Parser.action p q = .next v ∧ Parser.Restored w b inner t v ∧
    run p f 9 v.ctrl v.data.host = some (.done r.active.ctrl r.active.data.host) ∧
    Entry p w v b inner sender code t s r

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w z child : Start} {t : Store} {code : Raw.Block} {q : Positive.Suspended}
    {s : Chain} {bs : List UInt8} {a : Table}

theorem classified (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (verified : EchoFrameInput.verified bs = true) (parserOK : Parser.check p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w b frame inner code t q)
    (hit : 10 ∈ prefixBytes w) :
    (Limited p f w b inner t q ∧ ∀ serve, action p serve q = .fault .limit) ∨
    ∃ r, SentTo p f sender w b inner t q r ∧ ∀ serve, action p serve q = serve r := by
  rcases Parser.resumes same verified parserOK d read entry with ⟨stop,full⟩|⟨v,done,back⟩
  · exact .inl ⟨.inl full,fun _ => by rw [action,stop]⟩
  have guarded : ((store v).locals[22]?).bind Calls.word = some (Parser.length w) := by
    simp [back.answer,Calls.word,number]
  have enter : ¬ (Parser.length w = 0 ∨ Parser.length w = EchoBuffer.overflow) :=
    fun h => h.elim (line read hit).nonzero (line read hit).finite
  rcases reached point d read back hit with ⟨c,m,cut,limit⟩|⟨body,s,c,m,ran,sending⟩
  · refine .inl ⟨.inr ⟨v,c,m,done,back,cut,limit⟩,fun _ => ?_⟩
    simp only [action,done,invoke,guarded,if_neg enter,point.worker.receive.worker,cut]
  · refine .inr ⟨Positive.park v c m,⟨_,_,_,v,body,s,point,done,back,ran,sending⟩,fun _ => ?_⟩
    simp only [action,done,invoke,guarded,if_neg enter,point.worker.receive.worker,ran]

def Both (p : Schema.Program) (serve : Positive.Parser) (z child w : Start) (a : Table) :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := Positive.withTape w tape
    let r := a.resume 2 14 worker
    0 < (WorkerTurn.first worker).status → 10 ∈ prefixBytes worker →
    ∃ f b frame sender inner code t q,
      Child.Dispatch p f b (Positive.withTape z tape) root.budget cells 1 0
        (Positive.withTape child tape) worker ∧
      Positive.Read worker t ∧ Positive.Entry p worker b frame inner code t q ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker b t)
      Decision.Response p b worker r u ∧
      (∀ out, Choices.Chosen (machine p serve) r 2 out ↔ out = .running u) ∧
      (∀ d, Tasks.Selection.select (machine p serve) r 2 d = some u) ∧
      ((Limited p f worker b inner t q ∧
        (∀ out, Choices.Chosen (machine p serve) u 2 out ↔ out = .fault .limit) ∧
        ∀ d, Tasks.Selection.select (machine p serve) u 2 d = none) ∨
      ∃ r, SentTo p f sender worker b inner t q r ∧
        (∀ out, Choices.Chosen (machine p serve) u 2 out ↔
          Tasks.Fire (machine p serve) u 2 14 (serve r) out) ∧
        ∀ d, Tasks.Selection.select (machine p serve) u 2 d =
          Tasks.Selection.next (machine p serve) u 2 14 d (serve r))

theorem localRun (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (verified : EchoFrameInput.verified bs = true) (parserOK : Parser.check p = true)
    (handoff : EchoHandoff.verify p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p f b next) (serve : Positive.Parser) :
    Both p serve z child w a := by
  obtain ⟨_,_,sender,b',_,_,_,point⟩ := EchoHandoff.verified handoff
  cases Option.some.inj (worker.receive.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := WorkerTurn.readback b
  rw [sameCode,WorkerTurn.readback] at sameBody
  cases sameBody
  intro tape x r positive hit
  have updated := Positive.replay d tape
  have slot : r.tasks.read 2 = some (.live 14 x) := rfl
  obtain ⟨code,t,q,read,entry,answer,turn,select,chosen,moves⟩ :=
    Positive.workerAction point updated handoff positive slot grant (action p serve)
  refine ⟨_,_,_,sender,_,_,_,_,updated,read,entry,answer,turn,select,?_⟩
  rcases classified point same verified parserOK updated read entry hit with
    ⟨full,failed⟩|⟨sent,layout,call⟩
  · refine .inl ⟨full,?_,?_⟩
    · intro out
      rw [machine,chosen,failed]
      constructor
      · intro fired; cases fired; rfl
      · rintro rfl; exact .fault
    · intro choice
      rw [machine,moves,failed]
      rfl
  · refine .inr ⟨sent,layout,fun out => ?_,fun choice => ?_⟩
    · rw [machine,chosen,call]
    · rw [machine,moves,call]

private theorem append {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem fromBytes (inspected : Decision.inspect bs = some (p,s))
    (verified : EchoFrameInput.verified bs = true) (parserOK : Parser.check p = true)
    (serve : Positive.Parser) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming s grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (machine p serve) (.running s.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧ Both p serve z child w a := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,accept,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  obtain ⟨before,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted (Positive.handle p (action p serve))
  refine ⟨same,launch,z,child,w,accept,?_⟩
  intro r left right
  refine ⟨rfl,rfl,fun a either => ⟨?_,?_,localRun same verified parserOK checked.handoff d worker serve⟩⟩
  · rcases either with rfl|rfl
    · exact append before (Choices.reachable rows .childFirst).1
    · exact append before (Choices.reachable rows .together).1
  · rcases either with rfl|rfl <;> rfl

#print axioms classified
#print axioms localRun
#print axioms fromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
