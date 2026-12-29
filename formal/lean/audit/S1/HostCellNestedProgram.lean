import HostCellNestedSender

/-! The second turn of either scheduling order uses the original
    worker budget to parse and then send. A separately budgeted run
    determines the caller writeback only if the nested call returns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Parser (Cursor Frame)
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker.Joint.Single (cells)
open Positive (used prefixBytes)

def check (p : Schema.Program) : Bool :=
  Complete.check p && p.fns[5]?.any (function p)

def Delivered (p : Schema.Program) (sender : Func) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (w : Start) (t : Store) (q r : Positive.Suspended) : Prop :=
  ∃ v code j l base b fuel z s mid sent record a,
    Parser.action p q = .next v ∧ Parser.Restored w body inner t v ∧
    sender.body = some code ∧ r.active.data.host = Complete.send w v sender s ∧
    Counted p sender w v j l base b fuel z s mid sent record ∧
    execute p r = some a ∧ actual p sender w v body inner s code b record sent z a ∧
    match a with
    | .limit .. => action p r = .fault .limit
    | .returned c m => action p r = .next (Parser.restore r c m) ∧
        (Parser.restore r c m).aux = Child.rights cells.mu cells.atom ∧
        store (Parser.restore r c m) = EchoFrameCall.restored s record sent

variable {p : Schema.Program} {f sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w child parent : Start} {t : Store}
    {q r : Positive.Suspended} {bs : List UInt8} {chain : Chain}

theorem delivered (inspected : Decision.inspect bs = some (p,chain)) (ok : check p = true)
    (dispatch : Child.Dispatch p f body parent root.budget cells 1 0 child w)
    (read : Positive.Read w t) (call : Complete.SentTo p f sender w body inner t q r) :
    Delivered p sender body inner w t q r := by
  obtain ⟨prior,localBody⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,parse,move,writes,shape,lock⟩ := Complete.verified inspected prior
  obtain ⟨_,_,_,_,j,l,bound,_,_,_,_,_,_,_,v,point,_,_,_,act,back,follow⟩ :=
    Complete.continueFromBytes inspected parse move writes shape lock dispatch read call
  obtain ⟨_,_,_,u,code,_,_,parser,_,_,entry⟩ := call
  rw [act] at parser
  cases parser
  simp only [entry.slot,Option.any_some] at localBody
  let base : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  let b : Raw.Budget := ⟨bound,1⟩
  let fuel := 10 * bound + 4
  obtain ⟨⟨s,mid,sent,record,z,mem,count⟩,_⟩ := follow base b fuel Nat.zero_lt_one (Nat.le_refl _) (Nat.le_refl _)
  have ctrl : r.active.ctrl = Complete.entered v.ctrl body inner code := by rw [entry.exactly]; rfl
  have room : v.data.host.calls.room = 1 := by rw [back.host]; rfl
  have layoutOK : layout r = true := by
    have who : r.active.data.host.calls.live.fid = 5 := by rw [mem]; rfl
    simp [layout,who,entry.views,entry.loans,entry.destination,entry.space]
  obtain ⟨a,ran,valid⟩ := nested entry.slot entry.body localBody point.call.access.sendInfo
    Nat.zero_lt_one room count ctrl mem layoutOK entry.within
  refine ⟨v,code,j,l,base,b,fuel,z,s,mid,sent,record,a,act,back,entry.body,mem,count,ran,valid,?_⟩
  cases a with
  | limit => rw [action,ran]
  | returned c m =>
    obtain ⟨_,_,_,_,same⟩ := valid
    subst m
    exact ⟨by rw [action,ran],entry.handles,rfl⟩


abbrev machine (p : Schema.Program) := Complete.machine p (action p)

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
        (∀ out, Choices.Chosen (machine p) u 2 out ↔
          Tasks.Fire (machine p) u 2 14 (action p suspended) out) ∧
        ∀ d, Tasks.Selection.select (machine p) u 2 d =
          Tasks.Selection.next (machine p) u 2 14 d (action p suspended))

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
  obtain ⟨same,launch,z,child,w,accept,h⟩ :=
    Complete.fromBytes inspected parse localOK (action p)
  exact ⟨same,launch,z,child,w,accept,h.1,h.2.1,fun a order => by
    obtain ⟨path,slot,both⟩ := h.2.2 a order
    refine ⟨path,slot,?_⟩
    intro tape worker r pos hit
    obtain ⟨f,body,_,sender,inner,_,t,q,dispatch,read,_,response,_,select,next⟩ := both tape pos hit
    refine ⟨f,body,sender,inner,t,q,dispatch,read,response,select,?_⟩
    rcases next with cut|⟨s,call,fire,pick⟩
    · exact .inl cut
    · exact .inr ⟨s,call,delivered inspected ok dispatch read call,fire,pick⟩⟩

#print axioms delivered
#print axioms fromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
