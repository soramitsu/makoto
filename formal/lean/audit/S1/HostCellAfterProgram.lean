import HostCellAfterResult

/-! In either scheduling order, continue the nested invocation only
    when it actually returns under the worker's allowance. Count the
    sent prefix before passing control to the shift or recording lock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (prefixBytes)

def Reached (p : Schema.Program) (sender : Func) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (w : Start) (q r : Positive.Suspended) : Prop :=
  (Nested.action p r = .fault .limit ∧ action p r = .fault .limit ∧
    ∃ c m, Nested.execute p r = some (.limit c m) ∧ c.ticks = 64 ∧
      spent Raw.machine root.budget c = true) ∨
  ∃ v a j l base b fuel z s mid sent record d e,
    let x : Route := ⟨body,inner,d,e,w.ctrl.saved,a.ctrl.ticks⟩
    Parser.action p q = .next v ∧ Nested.action p r = .next a ∧
    Nested.execute p r = some (.returned a.ctrl a.data.host) ∧
    Counted p sender w v j l base b fuel z s mid sent record ∧
    a.data.host = Nested.returned v s record sent z ∧ a.ctrl = x.here 0 ∧
    v.ctrl.ticks + 7 < a.ctrl.ticks ∧ a.ctrl.ticks ≤ 64 ∧
    Source inner d e ∧ LockAt body ∧ Held w z a ∧ Outcome p w r x a z mid sent

variable {p : Schema.Program} {f sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w : Start} {t : Store}
    {q r : Positive.Suspended} {bs : List UInt8} {chain : Chain}

theorem continued (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (call : Complete.SentTo p f sender w body inner t q r)
    (delivery : Delivered p sender body inner w t q r) :
    Reached p sender body inner w q r := by
  obtain ⟨_,_,_,old,_,prior,point,parser,_,_,entry⟩ := call
  obtain ⟨v,code,j,l,base,b,fuel,z,s,mid,sent,record,a,act,back,_,memory,count,
    ran,valid,route⟩ := delivery
  rw [act] at parser
  have eq : v = old := Tasks.Action.next.inj parser
  subst old
  cases a with
  | limit c m =>
    exact .inl ⟨route,by simp [action,route],c,m,ran,valid.1,valid.2.1⟩
  | returned c m =>
    obtain ⟨live,below,clock,within,same⟩ := valid
    subst m
    obtain ⟨lock,d,e,src⟩ := sites inspected ok point
    let a := Parser.restore r c (Nested.returned v s record sent z)
    let x : Route := ⟨body,inner,d,e,w.ctrl.saved,a.ctrl.ticks⟩
    have held : Held w z a := restored entry back memory below record sent z
    have ctrl : a.ctrl = x.here 0 := by
      change c = ⟨Complete.pending body inner 9,w.ctrl.saved,c.ticks⟩
      rw [← back.closure,← show c.live = Complete.pending body inner 9 from live,
        ← show c.saved = v.ctrl.saved from below]
    have start : Nested.action p r = .next a := route.1
    exact .inr ⟨v,a,j,l,base,b,fuel,z,s,mid,sent,record,d,e,act,start,ran,count,rfl,ctrl,
      clock,within,src,lock,held,updateCount (x := x) point.call.worker src lock count
        start ctrl within rfl held⟩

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
        Reached p sender body inner worker q suspended ∧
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
    · have done := delivered inspected ok dispatch read call
      exact .inr ⟨s,call,done,continued inspected ok call done,fire,pick⟩⟩


#print axioms continued
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
