import HostCellAfterProgram
import HostCellBufferAction

/-! The worker's slot 16 survives both nested frames and the count
    update. Use the live slots and shared handle at site 47 to
    compute both arguments of the record callback. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def request (w : Start) (sent : Nat) : EchoLock.Request :=
  ⟨1,number (Positive.used w) .U64,number sent .U64⟩

structure Ready (p : Schema.Program) (body : EchoStart.Body) (w : Start) (sent : Nat)
    (y : Start) : Prop where
  top : y.ctrl.live.stack = .block ⟨body.loop.body,16⟩ :: Buffer.tail body
  fresh : y.ctrl.live.waited = false
  below : y.ctrl.saved.length = 1
  handles : y.aux = Child.rights cells.mu cells.atom
  apart : Separate y
  got : (store y).locals[16]? = some (number (Positive.used w) .U64)
  wrote : (store y).locals[17]? = some (number sent .U64)
  stop : (store y).locals[18]? = some (bit true)
  recognized : EchoLock.Record.recognized p = true
  captured : ∃ stmt, Raw.machine.fetch ⟨body.loop.body,16⟩ = some (stmt,⟨body.loop.body,17⟩) ∧
    EchoLock.capture p stmt (Buffer.handles y) = some (request w sent)

variable {p : Schema.Program} {f sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w a parent child : Start} {t : Store}
    {q r : Positive.Suspended} {bs : List UInt8} {chain : Chain}

theorem received (call : Complete.SentTo p f sender w body inner t q r)
    (delivery : Nested.Delivered p sender body inner w t q r)
    (read : Positive.Read w t) (start : Nested.action p r = .next a) :
    (store a).locals[16]? = some (number (Positive.used w) .U64) := by
  obtain ⟨_,_,_,old,_,prior,point,parser,_,_,entry⟩ := call
  obtain ⟨v,code,j,l,base,b,fuel,z,s,mid,sent,record,ans,act,back,_,memory,count,
    ran,valid,route⟩ := delivery
  rw [act] at parser
  have eq : v = old := Tasks.Action.next.inj parser
  subst old
  cases ans with
  | limit => rw [start] at route; contradiction
  | returned c m =>
    have same := Tasks.Action.next.inj (start.symm.trans route.1)
    subst a
    have data := entry.callers
    rw [memory] at data
    have prev : EchoReceive.put s 26 Raw.Full.empty = EchoReceive.put prior 26 Raw.Full.empty :=
      congrArg Calls.Act.store (List.cons.inj data).1
    rw [route.2.2,EchoFrameCall.restored,EchoReceive.putOther (by decide : 27 ≠ 16),
      EchoReceive.putOther (by decide : 26 ≠ 16),prev,EchoReceive.putOther (by decide : 26 ≠ 16)]
    exact (entry.decision.keepOld 16 (by decide)).trans read.got

private theorem captured {stmt : Stmt} {s : EchoLock.Frame} {x y : Raw.Full.Value}
    (prog : EchoLock.program p = true) (matchSite : EchoLock.site stmt = true) (handle : s.mutex 1 = some 1)
    (left : Raw.Full.load s.store ⟨16,[]⟩ = some x)
    (right : Raw.Full.load s.store ⟨17,[]⟩ = some y)
    (fit : (fits p false 64 (.Int .U64) x && fits p false 64 (.Int .U64) y) = true) :
    EchoLock.capture p stmt s = some ⟨1,x,y⟩ := by
  simp only [EchoLock.capture,prog,matchSite,Bool.and_self,handle,guard,
    show 0 < 1 by decide,ite_true,pure,bind,Option.bind,left,right,fit]

private theorem capture {sent : Nat} (inspected : Decision.inspect bs = some (p,chain))
    (ok : Nested.check p = true) (call : Complete.SentTo p f sender w body inner t q r)
    (handles : a.aux = Child.rights cells.mu cells.atom)
    (recv : (store a).locals[16]? = some (number (Positive.used w) .U64))
    (wrote : (store a).locals[17]? = some (number sent .U64))
    (width : Positive.used w ≤ 4096) (bound : sent ≤ 4096) :
    EchoLock.Record.recognized p = true ∧
    ∃ stmt, Raw.machine.fetch ⟨body.loop.body,16⟩ = some (stmt,⟨body.loop.body,17⟩) ∧
      EchoLock.capture p stmt (Buffer.handles a) = some (request w sent) := by
  obtain ⟨_,_,_,_,_,_,point,_⟩ := call
  obtain ⟨_,_,_,_,_,atLock⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨rep,_⟩ := Decision.inspectSound inspected
  obtain ⟨u,_,x,stmt,_,_,_,_,_,_,checked,link⟩ := EchoExit.checked atLock
  have up := (rep u).mp ((checked u).mpr rfl)
  subst u
  cases Option.some.inj (point.call.worker.symm.trans link.lock.fn)
  have loc := link.lock.place
  rw [EchoLockStep.position,point.worker.body] at loc
  have whereAt : some (EchoLockStep.Point.mk body.code body.loop.raw) = some x := loc
  cases whereAt
  refine ⟨link.recorder,stmt,link.lock.fetched,?_⟩
  have checks := link.lock.shared
  simp only [EchoShared.check,Bool.and_eq_true] at checks
  have prog := checks.1.1.1.1
  have handle : (Buffer.handles a).mutex 1 = some 1 := by
    simp only [Buffer.handles,handles]
    rfl
  exact captured prog link.lock.exactSite handle (Worker.Posting.loaded recv)
    (Worker.Posting.loaded wrote) (Bool.and_eq_true_iff.mpr
      ⟨Worker.Posting.typedWord width,Worker.Posting.typedWord bound⟩)

theorem ready (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (dispatch : Child.Dispatch p f body parent root.budget cells 1 0 child w)
    (read : Positive.Read w t) (call : Complete.SentTo p f sender w body inner t q r)
    (delivery : Nested.Delivered p sender body inner w t q r)
    (ran : After.action p r = .next a)
    (here : place Raw.machine a.ctrl.live.stack = 47) :
    ∃ sent, sent < Parser.length w ∧ a.ctrl.ticks ≤ 64 ∧ Ready p body w sent a := by
  rcases After.continued inspected ok call delivery with ⟨_,cut,_⟩|
    ⟨v,y,j,l,base,b,fuel,z,s,mid,sent,record,d,e,_,start,_,count,mem,_,_,_,_,_,_,result⟩
  · rw [ran] at cut; contradiction
  rcases result with ⟨_,_,_,_,_,cut⟩|⟨a',fin,_,ctrl,time,_,held,same,wrote,stop,choice⟩
  · rw [ran] at cut; contradiction
  cases Tasks.Action.next.inj (ran.symm.trans fin)
  rcases choice with ⟨short,_⟩|⟨_,other⟩
  · have got := received call delivery read start
    rw [store,mem] at got
    have recv : (store a).locals[16]? = some (number (Positive.used w) .U64) := by
      rw [same,count.counted.before 16 (by decide)]
      exact got
    obtain ⟨_,_,_,_,_,_,_,worker,_⟩ := dispatch.controls
    have width := (Positive.bytes read).2.2.2.1
    have bound := Nat.le_trans count.entry.pending (Nat.le_trans count.entry.inside width)
    obtain ⟨ok,site⟩ := capture inspected ok call held.handles recv wrote width bound
    rw [decide_eq_true short] at stop ctrl
    refine ⟨sent,short,time,?_,?_,?_,held.handles,held.separate,recv,wrote,stop,ok,site⟩
    · rw [ctrl]; rfl
    · rw [ctrl]; rfl
    · rw [held.parents,worker]; rfl
  · rw [here] at other; contradiction

#print axioms received
#print axioms ready
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
