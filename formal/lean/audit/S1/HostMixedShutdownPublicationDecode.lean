import HostMixedShutdownPublicationStart

/-! Recover the real constructor request, parent body, descriptor and
    capacity at the synchronous handoff. Read slots 5 and 3 directly
    without invoking either of the reader witnesses. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

structure Setup where
  job : Constructor.Request
  body : Raw.Block
  fd : Int
  cap : Nat

def readSetup (p : Schema.Program) (req : HostBox.Request emptyObs) (v : Mutex.Start) :
    Option Setup := do
  let job ← make p req.budget v
  let body ← (p.fns[10]?).bind (·.body)
  let .node (.number fd .I64) [] ← (store v).locals[5]? | none
  let .node (.number cap .U64) [] ← (store v).locals[3]? | none
  return ⟨job,body,fd,cap.toNat⟩

theorem readSlots (ctx : Context p (reader req) r x q addr cap)
    (ok : Passage.checked p worker slice = true)
    (mk : make p req.budget (listener req r x q addr y) = some job) :
    readSetup p req (listener req r x q addr y) =
      some ⟨job,Decision.code r x q,descriptor x addr,cap⟩ := by
  obtain ⟨_,src,_⟩ := Passage.observed ctx ok
  obtain ⟨_,layout⟩ := src.shape
  have exactStore : store (listener req r x q addr y) = payload r x addr y := by
    unfold listener
    split <;> rfl
  have lim : (payload r x addr y).locals[3]? = some (number cap .U64) := by
    simp [payload,Decision.tested,Decision.stored,got,EchoReceive.put,ctx.frame.limit]
  have listen : (payload r x addr y).locals[5]? = some (number (descriptor x addr) .I64) := by
    have slot := ctx.clean.1.atSlot (by decide : 5 ≤ 30) (number (descriptor x addr) .I64)
    simpa [payload,Decision.tested,Decision.stored,EchoReceive.put] using slot
  simp only [readSetup,mk,layout.fn,layout.program,exactStore,lim,listen,
    Option.bind_eq_bind,Option.bind_some]
  rfl

def checked (p : Schema.Program) (worker : Raw.Budget) (slice : Nat) : Bool :=
  Shallow.checked p && Minimum.checked p && Passage.checked p worker slice

def Prepared (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  ∃ z, readSetup p req v = some z ∧ 0 ≤ z.fd ∧
    Prefix p req service req.budget.depth minimum slice worker v z.job z.body z.fd z.cap ∧
    Verdict p req service req.budget.depth minimum slice worker v z.job z.body z.fd z.cap

variable {bs : List UInt8}

theorem dispatch (source : echo bs = some p) (ok : checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth) :
    TracePrefix.Covers (Prepared p req service minimum slice worker) (Dispatch.start p req) := by
  simp only [checked,Bool.and_eq_true] at ok
  apply TracePrefix.start source ok.1.1 id args depth
  intro r x q addr cap ctx good y filled _ time _
  obtain ⟨job,mk,proof⟩ := opening (level := req.budget.depth) (minimum := minimum)
    ctx ok.2 ok.1.2 id same good filled time
  exact ⟨_,readSlots ctx ok.2 mk,good,proof,proof.verdict ok.2⟩

theorem handoff (source : echo bs = some p) (ok : checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth) (hit : Dispatch.start p req = .handoff v) :
    Prepared p req service minimum slice worker v := by
  have ran := dispatch (minimum := minimum) source ok id args depth same
  rw [hit] at ran
  exact ran

#print axioms readSlots
#print axioms dispatch
#print axioms handoff
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
