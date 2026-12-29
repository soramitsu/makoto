import HostCellPostCountLock

/-! Continue the second worker turn through lock dispatch. The live table
    in either reviewed scheduling order supplies the initial mutex.
    A full write keeps its original continuation at shift site 44. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (prefixBytes)

def action (p : Schema.Program) (r : Positive.Suspended) : Act :=
  match After.action p r with
  | .next a => if place Raw.machine a.ctrl.live.stack == 47 then Buffer.lock p a else .next a
  | other => other

abbrev machine (p : Schema.Program) := Complete.machine p (action p)

def Dispatch (p : Schema.Program) (w : Start) (body : EchoStart.Body) (r : Positive.Suspended)
    (u : Table) : Prop :=
  (After.action p r = .fault .limit ∧ action p r = .fault .limit) ∨
  (∃ a, After.action p r = .next a ∧ place Raw.machine a.ctrl.live.stack = 44 ∧
    action p r = .next a) ∨
  ∃ a sent, After.action p r = .next a ∧ place Raw.machine a.ctrl.live.stack = 47 ∧
    sent < Parser.length w ∧ a.ctrl.ticks ≤ 64 ∧ Ready p body w sent a ∧
    action p r = Buffer.lock p a ∧
    (∀ out, Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit) ∧
    ∀ d, Tasks.Selection.Permitted (machine p) u 2 d → Tasks.Selection.select (machine p) u 2 d = none

variable {p : Schema.Program} {f sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w a parent child : Start} {t : Store}
    {q r : Positive.Suspended} {bs : List UInt8} {chain : Chain} {u : Table}

theorem classified (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (dispatch : Child.Dispatch p f body parent root.budget cells 1 0 child w)
    (read : Positive.Read w t) (call : Complete.SentTo p f sender w body inner t q r)
    (delivery : Nested.Delivered p sender body inner w t q r)
    (found : u.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (fire : ∀ out, Choices.Chosen (machine p) u 2 out ↔
      Tasks.Fire (machine p) u 2 14 (action p r) out) :
    Dispatch p w body r u := by
  rcases After.continued inspected ok call delivery with ⟨_,cut,_⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩
  · exact .inl ⟨cut,by rw [action,cut]⟩
  rcases result with ⟨_,_,_,_,_,cut⟩|⟨y,fin,_,_,_,_,_,_,_,_,choice⟩
  · exact .inl ⟨cut,by rw [action,cut]⟩
  rcases choice with ⟨_,short⟩|⟨_,full⟩
  · obtain ⟨sent,lt,time,atLock⟩ := ready inspected ok dispatch read call delivery fin short
    have live : action p r = Buffer.lock p y := by simp [action,fin,short]
    have blocked (out) : Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit := by
      rw [fire,live]
      exact firing atLock found (by decide) _ out
    refine .inr (.inr ⟨y,sent,fin,short,lt,time,atLock,live,blocked,?_⟩)
    intro d permitted
    cases step : Tasks.Selection.select (machine p) u 2 d with
    | none => rfl
    | some v =>
      have moved := Tasks.Selection.selected_iff.mp ⟨d,permitted,step⟩
      exact (nomatch (blocked (.running v)).mp moved)
  · exact .inr (.inl ⟨y,fin,full,by simp [action,fin,full]⟩)

def Second (p : Schema.Program) (parent child w : Start) (a : Table) : Prop :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := Positive.withTape w tape
    let r := a.resume 2 14 worker
    0 < (WorkerTurn.first worker).status → 10 ∈ prefixBytes worker →
    ∃ f body sender inner t q,
      Child.Dispatch p f body (Positive.withTape parent tape) root.budget cells 1 0
        (Positive.withTape child tape) worker ∧
      Positive.Read worker t ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker body t)
      Decision.Response p body worker r u ∧
      (∀ d, Tasks.Selection.select (machine p) r 2 d = some u) ∧
      ((Complete.Limited p f worker body inner t q ∧
        (∀ out, Choices.Chosen (machine p) u 2 out ↔ out = .fault .limit) ∧
        ∀ d, Tasks.Selection.select (machine p) u 2 d = none) ∨
      ∃ suspended, Complete.SentTo p f sender worker body inner t q suspended ∧
        Delivered p sender body inner worker t q suspended ∧
        Reached p sender body inner worker q suspended ∧
        Dispatch p worker body suspended u ∧
        (∀ out, Choices.Chosen (machine p) u 2 out ↔
          Tasks.Fire (machine p) u 2 14 (action p suspended) out) ∧
        ∀ d, Tasks.Selection.select (machine p) u 2 d =
          Tasks.Selection.next (machine p) u 2 14 d (action p suspended))

private theorem append {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem fromBytes (inspected : Decision.inspect bs = some (p,chain)) (ok : check p = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (machine p) (.running chain.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧ Second p z child w a := by
  obtain ⟨localOK,parse,_⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp ok).1
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,accept,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  have arrived := (Accept.scheduled (o := grant) input fn rfl rfl).approach
  have registered := (Mutex.contents chain grant (Mutex.joined arrived.joined)).2.1
  obtain ⟨before,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted
      (Positive.handle p (Complete.action p (action p)))
  refine ⟨same,launch,z,child,w,accept,rfl,rfl,?_⟩
  intro a either
  have both := Complete.localRun (a := a) same parse localOK checked.handoff d worker (action p)
  have found : a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
    rcases either with rfl|rfl <;> exact registered
  refine ⟨?_,?_,?_⟩
  · rcases either with rfl|rfl
    · exact append before (Choices.reachable rows .childFirst).1
    · exact append before (Choices.reachable rows .together).1
  · rcases either with rfl|rfl <;> rfl
  · intro tape worker r pos hit
    obtain ⟨f,body,_,sender,inner,_,t,q,dispatch,read,_,response,_,select,next⟩ := both tape pos hit
    refine ⟨f,body,sender,inner,t,q,dispatch,read,response,select,?_⟩
    rcases next with cut|⟨s,call,fire,pick⟩
    · exact .inl cut
    · have done := delivered inspected ok dispatch read call
      let u := r.resume 2 14 (WorkerTurn.opened worker body t)
      have valid : u.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := found
      exact .inr ⟨s,call,done,continued inspected ok call done,
        classified inspected ok dispatch read call done valid fire,fire,pick⟩

#print axioms classified
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
