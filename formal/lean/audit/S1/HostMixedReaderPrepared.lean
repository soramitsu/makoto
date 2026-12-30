import HostMixedReaderBoth
import EchoParentHost

/-! Both decoded configuration values occupy the caller's actual
    locals. Prepare the loopback listener request at PC 4 and consume
    its reply from the tape after the second read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

variable {x : Second obs}

def isListen : StmtKind → Bool
  | .Call (some 4) (.Fn 27) [.Const 5,.Value (.Const (.Int "9" .Usize)),
      .Value (.Copy 1),.Value (.Const (.Int "128" .U32))] [] => true
  | _ => false

def ready (p : Schema.Program) :=
  checks p && p.fns[10]?.any (fun f => EchoParent.listenOK p f &&
    (f.body.bind fun code => code[4]?).any fun next => isListen next.kind)

theorem site (h : Ran p req r) (ok : ready p = true) (ran : Parsed p r x) :
    EchoParent.listenOK p r.parent = true ∧ x.header.next.kind = EchoParent.listenOp := by
  simp only [ready,Bool.and_eq_true,h.shape.caller,Option.any_some,h.parent,ran.tail,
    Option.bind_some] at ok
  refine ⟨ok.2.1,?_⟩
  have stmt : isListen x.header.next.kind = true := ok.2.2
  unfold isListen at stmt
  split at stmt <;> try contradiction
  rename_i eq
  exact eq

theorem available (h : Ran p req r) (ok : checks p = true) (x : Second obs)
    (i : Nat) (low : 3 < i) (high : i ≤ 30) :
    HostLive.available (pair r x.answer) i = true := by
  have width : 30 < r.parent.locals.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (layout h ok).2.1).1
  have slot : (pair r x.answer).locals[i]? = some empty := by
    simp [pair,result,port,before,Reader.receive,Reader.put,EchoReceive.put,
      prepared h.shape.ready,fresh,show 0 ≠ i by omega,
      show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,
      show i < r.parent.locals.length by omega]
  unfold HostLive.available
  rw [slot]

theorem configuredAt (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    ∃ port cap, EchoParent.Configured (pair r x.answer) port cap := by
  obtain ⟨addr,addrEq,addrFit⟩ := h.word
  obtain ⟨n,nEq,nFit⟩ := ran.word
  have fit := (Raw.Full.rangeEq ..).mp nFit
  change 0 ≤ n ∧ n < 2^64 at fit
  have same : (n.toNat : Int) = n := Int.toNat_of_nonneg fit.1
  have slots := (layout h ok).2.1
  have cleared := (readyLimit h slots ran.word).1
  have initial := (clean h slots).1
  have slot : (port r).locals[1]? = some r.answer.value := initial.atSlot (by decide) _
  refine ⟨addr,n.toNat,cleared.write 3 ?_,?_,?_,addrFit,?_,
    available h ok x 4 (by decide) (by decide),available h ok x 26 (by decide) (by decide)⟩
  · rw [nEq]
    exact EchoReceive.numberFree ..
  · have read : (result r x.answer).locals[1]? = some r.answer.value :=
      (EchoReceive.putOther (s := port r) (i := 2) (v := x.answer.value)
        (by decide : 2 ≠ 1)).trans slot
    rw [← addrEq]
    exact (EchoReceive.putOther (by decide : 3 ≠ 1)).trans read
  · rw [same,← nEq]
    exact cleared.atSlot (by decide) _
  · unfold EchoCounter.ceiling
    omega

def accepted (r : Sample obs) (x : Second obs) (port : Int) :=
  let a := EchoParent.listenSite port
  let env := x.answer.memory
  let value := number (EchoParent.status env.tape a) .I64
  EchoParent.action (receive r x) (EchoReceive.put (pair r x.answer) a.dst value)
    (Host.charge a.call.op env.world) (Machine.tail env.tape)

theorem actualListen (h : Ran p req r) (ok : ready p = true) (ran : Parsed p r x) :
    ∃ port cap, EchoParent.Configured (pair r x.answer) port cap ∧
      HostLive.prepare p r.parent (pair r x.answer) x.header.next.kind =
        some (EchoParent.listenSite port) ∧
      effectAt Raw.machine (engine obs req.oracle) p r.parent (final req r x)
        (listener r x).live.stack =
        .ok {data := parent req r (accepted r x port)} := by
  have tested := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨listen,kind⟩ := site h ok ran
  obtain ⟨port,cap,clear⟩ := configuredAt h tested ran
  have request := EchoParent.listenReady listen clear.portWord clear.valid clear.listen clear.tickets
  rw [← kind] at request
  have caller : EchoParent.Caller p r.parent (receive r x) := ⟨h.shape.caller,rfl,rfl⟩
  have sent := EchoParent.hostStep caller request rfl clear.tickets
    x.answer.memory.world x.answer.memory.tape
  have plain := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (layout h tested).1).1).1
  refine ⟨port,cap,clear,request,?_⟩
  exact hostStep (stack := (listener r x).live.stack) (f := r.parent)
    (s := configured r x) (d := {data := accepted r x port}) plain sent
    req.oracle req.next (HostBox.start req r.parent r.frame).stock

#print axioms site
#print axioms available
#print axioms configuredAt
#print axioms actualListen
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
