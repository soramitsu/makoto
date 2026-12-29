import HostCellBufferLock

/-! The parser's continuation handles the zero case up to the live
    lock action. Other answers retain the restored worker cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def action (p : Schema.Program) (q : Positive.Suspended) : Act :=
  match Parser.action p q with
  | .next v =>
    if (store v).locals[22]? == some (number 0 .Usize) then
      match run p 4 v.ctrl v.data.host with
      | some (.cutoff ..) => .fault .limit
      | some (.done c m) => lock p (update v c m)
      | none => .fault .invalid
    else .next v
  | a => a

abbrev machine (p : Schema.Program) := Positive.host p grant (action p)

def Ending (p : Schema.Program) (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) (q : Positive.Suspended) :=
  (∃ c m, Parser.execute p q = some (.limit c m) ∧
    Parser.Valid (Parser.context w b inner t) (Parser.returned w t) (.limit c m)) ∨
  ∃ v, Parser.action p q = .next v ∧ Parser.Restored w b inner t v ∧
    ((∃ c m, run p 4 v.ctrl v.data.host = some (.cutoff c m) ∧
      Limit v.ctrl v.data.host c m) ∨
     ∃ c m stmt, run p 4 v.ctrl v.data.host = some (.done c m) ∧
       AtLock p w v b stmt (update v c m) ∧ action p q = lock p (update v c m))

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w z child v : Start} {t : Store} {q : Positive.Suspended} {a : Table}
    {bs : List UInt8} {code : Raw.Block} {stmt : Stmt}

theorem failure (ok : check p = true) (atLock : AtLock p w z b stmt v)
    (room : v.ctrl.ticks < 64) :
    ∃ code, Raw.step Raw.machine p root.budget {} v.ctrl =
        ⟨.call,.running,EchoLock.child (up v b).ctrl code⟩ ∧
      (Raw.step Raw.machine p root.budget {} (EchoLock.child (up v b).ctrl code)).status =
        .abort (if v.ctrl.ticks + 1 = 64 then .steps else .depth) := by
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨_,_,body,entry,call⟩ := acquired atLock room
  simp [Raw.beginAt,shape.root,shape.rootCode,Raw.start,Raw.machine] at entry
  subst body
  refine ⟨_,call,?_⟩
  have plan : Raw.plan p {} ⟨EchoLock.Record.callKind,0,fp 0⟩ =
      .call 16 false false (EchoLock.Record.code gp) := by
    simp [Raw.plan,EchoLock.Record.callKind,Raw.invoke,shape.helper,shape.helperCode]
  simp only [EchoLock.child,up,EchoLock.suspended,Raw.start,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,EchoLock.Record.closureCode,List.getElem?_cons_zero,
    Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false,root,plan,
    Raw.act,List.length_cons,atLock.below]
  split
  · rw [if_pos (by omega)]
    rfl
  · rw [if_neg (by omega : v.ctrl.ticks + 1 ≠ 64)]
    rfl

theorem classified (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (same : ∀ x, Raw.Represents bs x ↔ x = p) (verified : EchoFrameInput.verified bs = true)
    (parserOK : Parser.check p = true) (ok : check p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w b frame inner code t q)
    (short : Positive.used w < 4096) (missing : 10 ∉ Positive.prefixBytes w)
    (found : a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩) :
    Ending p w b inner t q ∧
      ∀ out, Tasks.Fire (machine p) a 2 14 (action p q) out ↔ out = .fault .limit := by
  have zero := (incomplete read).mpr ⟨short,missing⟩
  have fires (stop : action p q = .fault .limit) :
      ∀ out, Tasks.Fire (machine p) a 2 14 (action p q) out ↔ out = .fault .limit := by
    rw [stop]
    intro out
    constructor
    · intro fire; cases fire; rfl
    · rintro rfl; exact .fault
  rcases Parser.resumes same verified parserOK d read entry with ⟨stop,limit⟩|⟨v,back,restored⟩
  · exact ⟨.inl limit,fires (by rw [action,stop])⟩
  have answer := restored.answer
  rw [zero] at answer
  rcases reached point ok d read restored zero with ⟨c,m,done,cut⟩|⟨c,m,stmt,done,atLock⟩
  · exact ⟨.inr ⟨v,back,restored,.inl ⟨c,m,done,cut⟩⟩,fires (by simp [action,back,answer,done])⟩
  · have eq : action p q = lock p (update v c m) := by simp [action,back,answer,done]
    refine ⟨.inr ⟨v,back,restored,.inr ⟨c,m,stmt,done,atLock,eq⟩⟩,?_⟩
    rw [eq]
    exact firing ok atLock found (by decide) _

#print axioms failure
#print axioms classified
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
