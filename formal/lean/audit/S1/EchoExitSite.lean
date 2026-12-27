import EchoExitClock
import EchoExitData

/-! Locate the post-lock branch, loop test, first instruction of a new
    round, and close path in the same decoded worker. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw Full Goal EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6144

def increment : StmtKind := .Let 8 (.Binary .Add (.Copy 6) (.Const (.Int "1" .U64)))
def initial : Option Stmt → Bool
  | some ⟨.Let 8 (.Binary .Add (.Copy 6) (.Const (.Int "1" .U64))),5,_⟩ => true
  | _ => false

def verify (p : Schema.Program) : Bool :=
  (EchoLockStep.check p && EchoLock.Record.recognized p) && EchoClose.accepts p &&
  p.fns[7]?.any fun f => EchoReceive.declared p f && EchoReceive.localType f 7 .Bool &&
    (position f).any fun x => (inspect x).isSome && initial (x.loop.body[0]?)

def verifyBytes (bs : List UInt8) := (EchoLock.decode bs).any verify

structure Link (p : Schema.Program) (f : Func) (x : Point) (stmt : Stmt)
    (a b c : Span) (sp : Nat → Span) (atomic : EchoCounter.Site → Stmt) : Prop where
  lock : EchoLockStep.Site p f x stmt ⟨x.loop.body,17⟩
  progress : EchoLockStep.Progress p f x stmt ⟨x.loop.body,17⟩
  recorder : EchoLock.Record.recognized p = true
  site : stmt = ⟨EchoLock.kind,47,stmt.span⟩
  receive : EchoReceive.declared p f = true
  bitType : EchoReceive.localType f 7 .Bool = true
  shape : Shape x a b c
  beginAt : ∃ loc, x.loop.body[0]? = some ⟨increment,5,loc⟩
  close : EchoClose.Bundle p f sp x.body atomic

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p f x stmt a b c sp atomic, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      Link p f x stmt a b c sp atomic := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists] at pass
  obtain ⟨⟨⟨lock,recorder⟩,closing⟩,f,fn,⟨receive,ty⟩,x,point,⟨⟨a,b,c⟩,test⟩,inc⟩ := pass
  have accepted : EchoClose.verify bs = true := (Option.any_eq_true ..).mpr ⟨p,read,closing⟩
  obtain ⟨g,y,stmt,next,site⟩ := EchoLockStep.verified lock
  obtain ⟨q,h,sp,body,atomic,decode,repr,bundle⟩ := EchoClose.checked accepted
  rw [EchoLock.decodeExact] at read
  cases Option.some.inj (read.symm.trans decode)
  cases Option.some.inj (fn.symm.trans site.fn)
  cases Option.some.inj (fn.symm.trans bundle.worker)
  cases Option.some.inj (point.symm.trans site.place)
  obtain ⟨rfl,found⟩ := cursor site
  cases Option.some.inj (found.symm.trans bundle.body)
  refine ⟨_,_,_,_,_,_,_,_,_,read,repr,site,EchoLockStep.progress site recorder,recorder,
    EchoLock.siteExact site.exactSite,receive,ty,inspected test,?_,bundle⟩
  unfold initial at inc
  split at inc <;> try contradiction
  exact ⟨_,by assumption⟩

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt}
  {a b c : Span} {sp : Nat → Span} {atomic : EchoCounter.Site → Stmt}
  {s : Store} {m : Calls.State} {socket parent : Int} {rounds : Nat} {stopped : Bool}
  {w : Effects.World} {obs : Machine.Obs} {rs : Machine.Tape obs}

theorem Link.resumed (link : Link p f x stmt a b c sp atomic)
    {next : Window} {z : Config Window}
    (read : machine.fetch x.cur = some (stmt,next)) (whereAt : z.live.stack = .block next :: x.tail) :
    z.live.stack = afterLock x := by
  cases Option.some.inj (link.lock.fetched.symm.trans read)
  exact whereAt

theorem Link.closeStep (link : Link p f x stmt a b c sp atomic)
    (fid : m.live.fid = 7) (views : m.live.views = [])
    (ready : EchoClose.Start p f s socket parent) (w : Effects.World) (rs : Machine.Tape obs) :
    let r := (rs 0 (EchoClose.net socket)).val
    Machine.perform p ⟨Machine.put m s,w,rs⟩ EchoClose.close =
      .ok {data := ⟨Machine.put m (EchoClose.closed s r.status),EchoClose.charged w,Machine.tail rs⟩} := by
  intro r
  have marked : Machine.marked p EchoClose.close = true := by
    have shape := link.close.shape
    simp only [EchoClose.layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
    obtain ⟨_,g,found,⟨op,_⟩,_⟩ := shape
    simp [Machine.marked,EchoClose.close,found,(HostDispatch.metadataIff.mp op).1]
  have prep := EchoClose.prepared link.close.shape ready
  have call : Machine.check p (Machine.put m s) EchoClose.close = some (f,EchoClose.net socket) := by
    simp [Machine.check,Machine.put,fid,link.lock.fn,prep,Machine.writable,views,guard]
  have actual := (EchoClose.steps (w := w) link.close.shape ready
    (rs 0 (EchoClose.net socket)).property (old := 0) (by decide)).actual
  rw [Machine.perform,if_pos marked]
  simp only [call]
  change (match HostLive.step p f EchoClose.close obs s w r with
    | none => .error .invalid
    | some (out,u) => .ok {data := ⟨Machine.put (Machine.put m s) out,u,Machine.tail rs⟩} : X (Machine.Change obs)) = _
  rw [show HostLive.step p f EchoClose.close obs s w r = _ from actual]
  rfl

#print axioms checked
#print axioms Link.closeStep
end Makoto.S1.HostLive.EchoExit
