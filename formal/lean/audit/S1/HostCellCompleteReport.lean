import HostCellCompleteFirst

/-! Continue a delivered line with separate budgets for the checked
    calls and the lock callback. No extra steps or depth are assumed
    available on the 64-tick worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Worker (IOState)
open Worker.Inner (Steps)

def report (w : Start) (out : EchoBuffer.Result (IOState emptyObs)) : Worker.Record :=
  ⟨prefixBytes w,out.sent,out.attempts⟩

def Continued (p : Schema.Program) (f frame sender shift : Func) (sp : EchoFrameCall.Spans)
    (j l : Span) (x : EchoLockStep.Point) (stmt : Stmt) (w v : Start) (t : Store)
    (r : Positive.Suspended) (base : Meaning) (allowance : Raw.Budget) (fuel : Nat) : Prop :=
  First p sender v w r j l base allowance fuel ∧
  ∃ out last,
    EchoBuffer.Drain p v.data.host.calls.input
      (Worker.Writes p sender 1 base emptyObs v.data.host.calls.input allowance fuel)
      (io v) (buffer w) (used w) out ∧
    EchoBuffer.Safe (buffer w) (used w) out ∧
    Steps p frame sender shift v.data.host.calls sp j l 1 base allowance fuel
      t (io v) (buffer w) (used w) 0 last out ∧
    Worker.Inner.Ends t last out.buffer out.used (0 + out.sent.length) out.stop ∧
    out.sent = (prefixBytes w).take out.sent.length ∧ out.sent.length ≤ used w ∧
    Worker.Posting.Counts last (report w out) ∧
    Worker.Posting.Publishes p f x stmt ⟨x.loop.body,17⟩ last (report w out)

variable {p : Schema.Program} {f frame sender shift : Func} {b : EchoStart.Body}
    {next j l d e g : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w v z child : Start} {s t : Store} {code : Raw.Block} {q r : Positive.Suspended}
    {base : Meaning} {allowance : Raw.Budget} {fuel bound : Nat}
    {x : EchoLockStep.Point} {stmt : Stmt} {loc : Nat → Span} {atomic : EchoCounter.Site → Stmt}
    {bs : List UInt8} {chain : Chain}

theorem join (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (dispatch : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (back : Parser.Restored w b inner t v)
    (ran : run p f 9 v.ctrl v.data.host = some (.done r.active.ctrl r.active.data.host))
    (entry : Entry p w v b inner sender code t s r)
    (frames : EchoTyped.Frames p) (shifts : EchoTyped.Shifts p)
    (correct : EchoSend.Guarantee p sender bound) (valid : Worker.reportOK p sender = true)
    (write : EchoWriteback.Site p f shift j l)
    (link : EchoExit.Link p f x stmt d e g loc atomic)
    (base : Meaning) (depth : 0 < allowance.depth) (time : bound ≤ allowance.steps)
    (enough : 10 * bound + 4 ≤ fuel) :
    Continued p f frame sender shift sp j l x stmt w v t r base allowance fuel := by
  have live : v.data.host.calls.live.fid = 7 := by
    rw [back.host,Parser.back,Parser.context,dispatch.service]
  have views : v.data.host.calls.live.views = [] := by
    rw [back.host,Parser.back,Parser.context,dispatch.service]
  have room : 0 < v.data.host.calls.room := by rw [back.host]; exact Nat.zero_lt_one
  have init : EchoFrameCall.Start t 1 (buffer w) (used w) 0 := by
    simpa only [Nat.zero_add,buffer,used] using read.start
  have ctx : Worker.Inner.Context p f frame sender shift v.data.host.calls sp j l :=
    ⟨point.call,write,valid,live,views,room⟩
  have sends := Worker.writes (conn := 1) correct (by decide) depth time enough base emptyObs
    v.data.host.calls.input
  obtain ⟨out,drain⟩ := EchoBuffer.drain frames shifts sends v.data.host.calls.input (io v) init.ready
  have safe := drain.safe init.ready
  obtain ⟨last,steps,done⟩ := Worker.Inner.follow ctx drain init
  obtain ⟨len,_,positive,width,_⟩ := Positive.bytes read
  have counts : Worker.Posting.Counts last (report w out) := by
    refine ⟨?_,?_,?_⟩
    · simp only [report,len]
      exact (done.before 16 (by decide) (by decide) (by decide)).trans read.got
    · simpa only [report,Nat.zero_add] using done.counter
    · exact ⟨by rw [show (report w out).received.length = used w from len]; exact positive,
        by change (prefixBytes w).length ≤ 4096; omega,
        Nat.le_trans safe.bounded width,Nat.le_trans safe.attempts width⟩
  exact ⟨first point back ran entry steps,_,_,drain,safe,steps,done,by
      rw [← entry.line.written]; exact safe.front,
    safe.bounded,counts,counts.publish link⟩

/-- Recover all the independent call proofs from the same Core bytes.
    The first activation in the sender proof must match the one delivered
    on the bounded worker branch. -/
theorem continueFromBytes (inspected : Decision.inspect bs = some (p,chain))
    (parse : EchoFrameInput.verified bs = true) (move : EchoShiftInput.verified bs = true)
    (writes : EchoSend.verify bs = true) (shape : Worker.Inner.verify p = true)
    (atLock : EchoExit.verifyBytes bs = true)
    (dispatch : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (delivered : SentTo p f sender w b inner t q r) :
    ∃ frame shift next sp j l bound x stmt d e g loc atomic v,
      EchoHandoff.Bridge p f frame sender b next sp inner ∧
      EchoWriteback.Site p f shift j l ∧ EchoSend.Guarantee p sender bound ∧
      EchoExit.Link p f x stmt d e g loc atomic ∧
      Parser.action p q = .next v ∧ Parser.Restored w b inner t v ∧
      ∀ (base : Meaning) (allowance : Raw.Budget) (fuel : Nat),
      0 < allowance.depth → bound ≤ allowance.steps → 10 * bound + 4 ≤ fuel →
      Continued p f frame sender shift sp j l x stmt w v t r base allowance fuel := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,_,_,v,_,_,point,act,back,ran,entry⟩ := delivered
  obtain ⟨u,_,_,_,firstRead,cert,_,correct⟩ := EchoSend.total writes
  have up := (same u).mp ((firstRead u).mpr rfl)
  subst u
  cases Option.some.inj (point.call.access.sendFn.symm.trans cert.fn)
  simp only [Worker.Inner.verify,Bool.and_eq_true,Option.any_eq_true] at shape
  obtain ⟨⟨⟨_,write⟩,_,fn,valid⟩,_⟩ := shape
  cases Option.some.inj (point.call.access.sendFn.symm.trans fn)
  obtain ⟨_,_,_,_,write⟩ := EchoWriteback.verified write
  cases Option.some.inj (point.call.worker.symm.trans write.worker)
  obtain ⟨u,_,_,_,_,_,_,_,_,_,checked,link⟩ := EchoExit.checked atLock
  have up := (same u).mp ((checked u).mpr rfl)
  subst u
  cases Option.some.inj (point.call.worker.symm.trans link.lock.fn)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,point,write,correct,link,act,back,?_⟩
  intro base allowance fuel depth time enough
  exact join point dispatch read back ran entry (EchoTyped.frames same parse)
    (EchoTyped.shifts same move) correct valid write link base depth time enough

/-- Check all call and boundary evidence on the one program recovered
    at inspection. Carry out the canonical decoding only once. -/
def check (p : Schema.Program) : Bool :=
  Parser.check p && Worker.Inner.verify p && EchoExit.verify p &&
  ((p.fns[20]?.any fun f => EchoFrameInput.check p f && EchoFrameInput.contract f.ensures) &&
    EchoRows.selected EchoRows.Frame.allRows p 20) &&
  ((p.fns[6]?.any fun f => EchoShiftInput.check p f && EchoShiftInput.output f) &&
    EchoRows.selected EchoRows.Shift.allRows p 6) &&
  (SendRows.acceptsLoop p 5 SendRows.echo && p.fns[5]?.any (EchoSend.check p))

theorem verified (inspected : Decision.inspect bs = some (p,chain)) (ok : check p = true) :
    Parser.check p = true ∧ EchoFrameInput.verified bs = true ∧
    EchoShiftInput.verified bs = true ∧ EchoSend.verify bs = true ∧
    Worker.Inner.verify p = true ∧ EchoExit.verifyBytes bs = true := by
  have read : EchoLock.decode bs = some p := by
    simp only [Decision.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at inspected
    obtain ⟨u,read,_,_,_,_,_,_,_,_,_,_,rest⟩ := inspected
    obtain ⟨rfl,_⟩ := rest
    exact read
  have inputs : EchoModel.decode bs = some p := read
  have calls : WindowRows.decode bs = some p := read
  simp only [check,Bool.and_eq_true] at ok
  simp only [Parser.check] at ok
  refine ⟨ok.1.1.1.1.1,?_,?_,?_,ok.1.1.1.1.2,?_⟩
  · simpa only [EchoFrameInput.verified,inputs,Option.any_some,Bool.and_eq_true] using ok.1.1.2
  · simpa only [EchoShiftInput.verified,inputs,Option.any_some,Bool.and_eq_true] using ok.1.2
  · simpa only [EchoSend.verify,calls,Option.any_some,Bool.and_eq_true] using ok.2
  · simpa only [EchoExit.verifyBytes,read,Option.any_some] using ok.1.1.1.2

#print axioms verified
#print axioms join
#print axioms continueFromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
