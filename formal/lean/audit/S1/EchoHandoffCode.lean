import EchoHandoffOpen

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open HostLive.StaticFlow
open EchoReceive (localType)
variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body} {next : Span}
  {sp : EchoFrameCall.Spans}

/-- The inner loop has a separate guard computation, followed by the
    range check and call through the frame loan. -/
structure Inner where
  head : Span
  inv : List Clause
  dec : List Schema.Spec
  body : Raw.Block
  unroll : Bool

def Inner.kind (a : Inner) : StmtKind :=
  .While [⟨.Let 19 EchoFrameCall.headOp,23,a.head⟩] (.Copy 19) a.inv a.dec a.body a.unroll

def reset : Raw.Block → Bool
  | ⟨.Let 17 (.Use (.Const (.Int "0" .U64))),20,_⟩ ::
    ⟨.Let 18 (.Use (.Const (.Bool false))),21,_⟩ :: _ => true
  | _ => false

def verify (p : Schema.Program) : Bool :=
  EchoStart.verify p && EchoFrameCall.verify p && p.fns[7]?.any fun f =>
    localType f 16 (.Int .U64) && localType f 17 (.Int .U64) && localType f 18 .Bool &&
    (f.body.bind EchoStart.read).any fun b => reset (b.loop.tail.drop 9)

def verifyBytes (bs : List UInt8) : Bool := (EchoReceive.decode bs).any verify

def path (sp : Span) := EchoReceive.path sp false ++ ops

structure Bridge (p : Schema.Program) (f frame sender : Func) (b : EchoStart.Body)
    (next : Span) (sp : EchoFrameCall.Spans) (inner : Inner) : Prop where
  worker : EchoStart.Worker p f b next
  call : EchoFrameCall.Site p f frame sender sp
  got : localType f 16 (.Int .U64) = true
  acc : localType f 17 (.Int .U64) = true
  stop : localType f 18 .Bool = true
  code : (b.loop.tail.take 11).map (fun x => (x.site,x.kind)) =
    (path next).map (fun x => (x.1,x.2.1))
  loop : ∃ loc, b.loop.tail[11]? = some ⟨inner.kind,22,loc⟩
  body : (inner.body.take 9).map (fun x => (x.site,x.kind)) = EchoFrameCall.sites sp

private theorem resets {code : Raw.Block} (yes : reset code = true) :
    (code.take 2).map (fun x => (x.site,x.kind)) = ops.map (fun x => (x.1,x.2.1)) := by
  unfold reset at yes
  split at yes <;> cases yes
  rfl

private theorem loopAt {body : Raw.Block} (decl : f.body = some b.code)
    (ok : Worker.instructions f = some body) :
    ∃ a : Inner, (∃ loc, b.loop.tail[11]? = some ⟨a.kind,22,loc⟩) ∧ a.body = body := by
  unfold Worker.instructions at ok
  rw [decl] at ok
  change (do
    let ⟨.While [⟨.Let 19 (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))),23,_⟩]
      (.Copy 19) _ _ body _,22,_⟩ ← b.loop.tail[11]? | none
    return body) = some body at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,found,rest⟩ := ok
  split at rest <;> cases rest
  exact ⟨⟨_,_,_,_,_⟩,⟨_,found⟩,rfl⟩

theorem verified (yes : verify p = true) :
    ∃ f frame sender b next sp inner, Bridge p f frame sender b next sp inner := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true] at yes
  obtain ⟨⟨start,send⟩,f,idx,⟨⟨got,acc⟩,stop⟩,b,decl,zeros⟩ := yes
  obtain ⟨_,bd,_,worker⟩ := EchoStart.verified start
  cases Option.some.inj (idx.symm.trans worker.receive.worker)
  obtain ⟨_,_,_,_,call⟩ := EchoFrameCall.verified send
  cases Option.some.inj (idx.symm.trans call.worker)
  rw [worker.body] at decl
  have e : some bd = some b := decl
  cases e
  obtain ⟨body,loop,opening⟩ := call.code
  obtain ⟨a,loc,eq⟩ := loopAt worker.body loop.code
  refine ⟨_,_,_,_,_,_,a,worker,call,got,acc,stop,?_,loc,by rw [eq]; exact opening⟩
  rw [show 11 = 9 + 2 from rfl,List.take_add,List.map_append,worker.continuation,resets zeros]
  rfl

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f frame sender b next sp inner, Bridge p f frame sender b next sp inner := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
end Makoto.S1.Raw.Full.Goal.EchoHandoff
