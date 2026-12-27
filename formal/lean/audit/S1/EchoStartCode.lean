import EchoStartEntry

/-! Decode the worker and check the original receive boundary. Preserve
    the actual loop clauses and source locations in the control state. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Body where
  arraySpan : Span
  usedSpan : Span
  roundsSpan : Span
  loopSpan : Span
  loop : Loop
  tail : Raw.Block

def Body.code (b : Body) : Raw.Block :=
  [⟨.Let 4 array,0,b.arraySpan⟩,⟨.Let 5 (zero .Usize),1,b.usedSpan⟩,
    ⟨.Let 6 (zero .U64),2,b.roundsSpan⟩,⟨b.loop.kind,3,b.loopSpan⟩] ++ b.tail

def read : Raw.Block → Option Body
  | ⟨.Let 4 (.Repeat (.Const (.Int "0" .U8)) 4096),0,s0⟩ ::
    ⟨.Let 5 (.Use (.Const (.Int "0" .Usize))),1,s1⟩ ::
    ⟨.Let 6 (.Use (.Const (.Int "0" .U64))),2,s2⟩ ::
    ⟨.While [⟨.Let 7 (.Binary .Lt (.Copy 6) (.Const (.Int "1000000" .U64))),4,s4⟩]
      (.Copy 7) inv dec
      (⟨.Let 8 (.Binary .Add (.Copy 6) (.Const (.Int "1" .U64))),5,s5⟩ ::
       ⟨.Assign ⟨6,[]⟩ (.Copy 8),6,s6⟩ ::
       ⟨.Let 9 (.Binary .Eq (.Copy 5) (.Const (.Int "4096" .Usize))),7,s7⟩ ::
       ⟨.If (.Copy 9) [⟨.Break 0,9,s9⟩] [],8,s8⟩ :: rest) unroll,3,s3⟩ :: tail =>
    some ⟨s0,s1,s2,s3,⟨inv,dec,rest,unroll,s4,s5,s6,s7,s8,s9⟩,tail⟩
  | _ => none

theorem readExact {xs : Raw.Block} {b : Body} (ok : read xs = some b) : xs = b.code := by
  unfold read at ok
  split at ok <;> cases ok
  rfl

def verify (p : Schema.Program) : Bool :=
  EchoReceive.verify p && EchoClosure.check p && p.fns[7]?.any fun f =>
    f.locals.length == 38 && localType f 3 (.Int .U64) && localType f 6 (.Int .U64) &&
    localType f 7 .Bool && localType f 8 (.Int .U64) && localType f 9 .Bool &&
    Calls.writable f 6 && (f.body.bind read).isSome

structure Worker (p : Schema.Program) (f : Func) (b : Body) (next : Span) : Prop where
  receive : EchoReceive.Site p f next
  closure : EchoClosure.check p = true
  width : f.locals.length = 38
  parent : localType f 3 (.Int .U64) = true
  round : localType f 6 (.Int .U64) = true
  condition : localType f 7 .Bool = true
  increment : localType f 8 (.Int .U64) = true
  atEnd : localType f 9 .Bool = true
  writable : Calls.writable f 6 = true
  body : f.body = some b.code
  continuation : (b.loop.tail.take 9).map (fun x => (x.site,x.kind)) =
    beginOps next ++ continueOps

variable {p : Schema.Program} {f : Func} {b : Body} {next : Span}

theorem verified (ok : verify p = true) : ∃ f b next, Worker p f b next := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq,Option.isSome_iff_exists,
    Option.bind_eq_some_iff] at ok
  obtain ⟨⟨recv,closure⟩,f,fn,⟨⟨⟨⟨⟨⟨width,id⟩,n⟩,guard⟩,plus⟩,buf⟩,writable⟩,
    b,xs,code,matched⟩ := ok
  obtain ⟨g,next,site⟩ := EchoReceive.verified recv
  have eq := site.worker
  rw [fn] at eq
  cases eq
  rw [readExact matched] at code
  refine ⟨f,b,next,site,closure,width,id,n,guard,plus,buf,writable,code,?_⟩
  obtain ⟨ys,atBlock,ops⟩ := site.instructions
  unfold EchoReceive.block at atBlock
  rw [code] at atBlock
  have length : (b.loop.tail.take 9) = ys := Option.some.inj atBlock
  rw [length]
  exact ops

def verifyBytes (bs : List UInt8) := (EchoReceive.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f b next, Worker p f b next := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
end Makoto.S1.Raw.Full.Goal.EchoStart
