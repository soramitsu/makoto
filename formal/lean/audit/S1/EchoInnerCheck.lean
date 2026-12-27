import EchoInnerLoop
import EchoStartHandoff
import EchoWorkerService

/-! The released loop uses the same sender as the total host proof and
    the same worker as the closure entry and socket close. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}


def verify (p : Schema.Program) : Bool :=
  EchoStart.verify p && EchoFrameCall.verify p && EchoWriteback.verify p &&
    p.fns[5]?.any (reportOK p) && p.fns[6]?.any (fun g => g.intrinsic.isNone && Calls.signature g)

def verifyBytes (bs : List UInt8) := (EchoReceive.decode bs).any verify

structure Bundle (p : Schema.Program) (f frame sender shift : Func)
    (a : Spans) (j l : Schema.Span) (bound : Nat) : Prop where
  service : Service p
  start : ∃ body span, EchoStart.Worker p f body span
  head : EchoFrameCall.Site p f frame sender a
  write : EchoWriteback.Site p f shift j l
  report : reportOK p sender = true
  ordinary : shift.intrinsic = none
  signature : Calls.signature shift = true
  guarantee : EchoSend.Guarantee p sender bound

variable {bound : Nat}

theorem checked (svc : Service p) (ok : verify p = true) :
    ∃ f frame sender shift a j l bound, Bundle p f frame sender shift a j l bound := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨startup,head⟩,write⟩,g,sendFn,report⟩,h,shiftFn,ordinary,sig⟩ := ok
  obtain ⟨f,frame,sender,a,first⟩ := EchoFrameCall.verified head
  obtain ⟨_,shift,j,l,last⟩ := EchoWriteback.verified write
  obtain ⟨_,body,span,entry⟩ := EchoStart.verified startup
  obtain ⟨_,code,rows,proof,run,_⟩ := svc.sender
  cases Option.some.inj (first.worker.symm.trans last.worker)
  cases Option.some.inj (first.worker.symm.trans entry.receive.worker)
  cases Option.some.inj (first.access.sendFn.symm.trans sendFn)
  cases Option.some.inj (first.access.sendFn.symm.trans proof.fn)
  cases Option.some.inj (last.target.found.symm.trans shiftFn)
  exact ⟨_,_,_,_,_,_,_,_,svc,⟨_,_,entry⟩,first,last,report,ordinary,sig,run⟩

theorem linked {bs : List UInt8} (svc : Worker.together bs = true) (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f frame sender shift a j l bound, Bundle p f frame sender shift a j l bound := by
  obtain ⟨p,same,service⟩ := Worker.service svc
  obtain ⟨u,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have exact : decodeAll bs = some u := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (same u).mp ((uniqueAt exact u).mpr rfl)
  subst u
  exact ⟨_,same,checked service yes⟩

theorem Bundle.run (bundle : Bundle p f frame sender shift a j l bound)
    (active : m.live.fid = 7) (views : m.live.views = []) (room : 0 < m.room)
    (start : Start s fd xs u acc) (signed : Data.inRange .I64 fd = true)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (w : IOState obs) :
    ∃ out finalStore, EchoBuffer.Drain p m.input (Writes p sender fd base obs m.input b fuel) w xs u out ∧
      EchoBuffer.Safe xs u out ∧ (out.stop = false → out.sent.length + out.used = u) ∧
      Steps p frame sender shift m a j l fd base b fuel s w xs u acc finalStore out ∧
      Ends s finalStore out.buffer out.used (acc+out.sent.length) out.stop := by
  obtain ⟨out,drain,safe,kept⟩ := drainReady bundle.service.boundaries.questions
    bundle.guarantee signed depth steps enough base obs m.input w start.ready
  have ctx : Context p f frame sender shift m a j l :=
    ⟨bundle.head,bundle.write,bundle.report,active,views,room⟩
  obtain ⟨t,trace,done⟩ := follow ctx drain start
  exact ⟨_,_,drain,safe,kept,trace,done⟩

#print axioms linked
#print axioms Bundle.run
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
