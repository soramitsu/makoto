import HostMixedPollingBoundary
import HostTaskPositiveExit
import HostTaskPositiveSleep

/-! The second loop reads the atomic word before deciding whether
    to leave or to park. The ordinary frame can carry the auxiliary
    record left at slot 38 by an earlier refused launch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

structure Spans where
  request : Span
  compare : Span
  branch : Span
  leave : Span
  park : Span
  copy : Span

def leave (z : Spans) : Raw.Block := [⟨.Break 0,71,z.leave⟩]

def code (z : Spans) : Raw.Block :=
  [⟨.Call (some 46) (.Fn 22) [.Shared ⟨17,[.Deref]⟩] [],68,z.request⟩,
   ⟨.Let 47 (.Binary .Ge (.Copy 46) (.Copy 22)),69,z.compare⟩,
   ⟨.If (.Copy 47) (leave z) [],70,z.branch⟩,
   ⟨.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,z.park⟩,
   ⟨.Let 49 (.Use (.Copy 48)),73,z.copy⟩]

def loop (z : Spans) : Raw.Loop := ⟨67,[],.Const (.Bool true),[],[],code z⟩
def rest (body : Raw.Block) (z : Spans) : Raw.Spine Raw.Window :=
  [.loop (loop z) .body false,.block ⟨body,25⟩]
def atPC (body : Raw.Block) (z : Spans) (i n : Nat) := cursor (code z) i (rest body z) n
def rights (v : Mutex.Start) :=
  v.aux = Mutex.Accept.fixed ∨ v.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 []))

structure Layout (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans) : Prop where
  request : EchoCounter.accepts p = true
  delay : Listener.Positive.declaration p = true
  word : field f 46 (.Int .U64) = true
  flag : field f 47 .Bool = true
  result : field f 48 (.Int .I64) = true
  copy : field f 49 (.Int .I64) = true
  output : f.ret = .Int .U8
  atomic : EchoClose.dropSlot f 17 = some 17
  mutex : EchoClose.dropSlot f 12 = some 12
  bodyAt : f.body = some body
  entry : ∃ limit loc, body[24]? = some ⟨.While [] (.Const (.Bool true)) [] [] (code z) limit,67,loc⟩
  drops : ∃ first second last,
    body[25]? = some ⟨.Drop ⟨17,[]⟩,74,first⟩ ∧
    body[26]? = some ⟨.Drop ⟨12,[]⟩,75,second⟩ ∧
    body[27]? = some ⟨.Return (some (.Const (.Int "0" .U8))),76,last⟩

structure Live (p : Schema.Program) (f : Func) (v : Mutex.Start) (fd : Int) (cap total : Nat) :
    Prop where
  base : Frame p f {v with aux := Mutex.Accept.fixed}
  data : Count p f (store v) fd cap total
  held : rights v
  bounds : 0 < cap ∧ cap ≤ total ∧ total < 2^64

structure Ready (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (v : Mutex.Start) (fd : Int) (cap total : Nat) : Prop extends Live p f v fd cap total where
  ctrl : v.ctrl = atPC body z 0 v.ctrl.ticks

variable {z : Spans}

theorem Live.sameValues (h : Live p f v fd cap total) : Listener.Positive.same v ⟨cap,total,fd⟩ = true := by
  simp [Listener.Positive.same,h.data.limit,h.data.listener,h.data.count,h.data.parent,waiter,
    Nat.ne_of_gt h.bounds.1]

theorem Live.atLimit (h : Live p f v fd cap total) : Listener.Positive.reached v = some ⟨cap,total,fd⟩ := by
  have pos : 0 < (cap : Int) ∧ (cap : Int) < 2^64 := by have := h.bounds; omega
  have valid : (cap : Int) ≤ total ∧ (total : Int) < 2^64 ∧ 0 ≤ fd := by
    have := h.bounds; have := h.data.positive; omega
  simp [Listener.Positive.reached,Listener.Positive.limit,h.data.limit,h.data.count,h.data.listener,h.data.parent,
    waiter,Nat.ne_of_gt h.bounds.1,number,guard,valid.2.2,h.data.signed]
  rw [if_pos (by omega)]
  simp [show cap ≤ total from h.bounds.2.1,show (total : Int) < 18446744073709551616 by omega]

theorem Live.running {stack : Raw.Spine Raw.Window} (h : Live p f v fd cap total)
    (ctrl : v.ctrl = state n stack) : Listener.Positive.active v = true := by
  have clear : vacant v.data = true := by
    change ((store v).locals[12]? == some Raw.Full.empty &&
      (store v).locals[17]? == some Raw.Full.empty) = true
    simp [h.data.mutex,h.data.counter]
  have calls : v.data.host.calls.live.fid = 10 := h.base.caller.active
  have saved : v.data.host.calls.saved = [] := h.base.saved
  have back : v.data.host.calls.live.back = [] := h.base.back
  have views : v.data.host.calls.live.views = [] := h.base.caller.views
  simp [Listener.Positive.active,calls,saved,back,views,clear,ctrl,state]

theorem room {ty : Schema.Ty} (live : Count p f s fd cap total) (decl : field f i ty = true) :
    EchoCounter.writable s i := by
  obtain ⟨localDecl,index,_⟩ := (Option.any_eq_true ..).mp decl
  have enough := (List.getElem?_eq_some_iff.mp index).choose
  have len : s.locals.length = f.locals.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp live.shape).1
  have here := List.getElem?_eq_getElem (show i < s.locals.length by omega)
  exact ⟨_,here,live.toClean.owners i _ here⟩

theorem Live.writable {ty : Schema.Ty} (h : Live p f v fd cap total) (decl : field f i ty = true)
    (high : 45 < i) : canWrite v i = true := by
  obtain ⟨value,hit,free⟩ := room h.data decl
  have aux : v.aux i = none := by
    rcases h.held with saved|saved <;>
      simp [saved,Mutex.Accept.fixed,EchoShared.install,setSlot,Mutex.prior,
        show i ≠ 12 by omega,show i ≠ 17 by omega,show i ≠ 38 by omega]
  simp [canWrite,aux,hit,free]

theorem carrySteps {xs : List Nat} (ok : Listener.Positive.steps b p f xs v = some w)
    (aux : S1.Frame) : Listener.Positive.steps b p f xs (carry v aux) = some (carry w aux) := by
  induction xs generalizing v with
  | nil => cases ok; rfl
  | cons i xs ih =>
    simp only [Listener.Positive.steps,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨_,clear,q,hit,tail⟩ := ok
    exact ⟨_,clear,_,carryStep hit aux,ih tail⟩

#print axioms Live.atLimit
#print axioms Live.running
#print axioms Live.writable
#print axioms carrySteps
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
