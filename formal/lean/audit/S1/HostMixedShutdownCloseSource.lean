import HostMixedPollingExit

/-! Decode the saved status and wait loop on the same parent
    that reached the checked listener close at site 65. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

namespace Shutdown.Close
open Listener.Positive (readyClose answerAt closedSlots waitSites active same reply Issued)
open Worker.Joint.Listener (save)
variable {limit : Listener.Positive.Limit} {block : Raw.Block} {g : Func} {t₀ : Mutex.Start}

def waiting : Option Stmt → Option Raw.Block
  | some ⟨.While [] (.Const (.Bool true)) [] [] block _,67,_⟩ => some block
  | _ => none

def check (p : Schema.Program) :=
  p.fns[10]?.any fun f => field f 45 (.Int .I64) && f.body.any fun body =>
    (waiting body[24]?).any fun block => block[0]?.any fun stmt => stmt.site == 68

def waitLoop (block : Raw.Block) : Raw.Loop :=
  ⟨67,[],.Const (.Bool true),[],[],block⟩

def pollAt (body block : Raw.Block) (n : Nat) :=
  Capacity.cursor block 0 [.loop (waitLoop block) .body false,.block ⟨body,25⟩] n

structure Verified (p : Schema.Program) (f : Func) (body block : Raw.Block) : Prop where
  slot : field f 44 (.Int .I64) = true
  copy : field f 45 (.Int .I64) = true
  leaf : ∃ g, p.fns[28]? = some g ∧ g.body = none
  close : ∃ loc, body[22]? = some ⟨Worker.Joint.Listener.close,65,loc⟩
  store : ∃ loc, body[23]? = some ⟨save,66,loc⟩
  wait : waiting body[24]? = some block
  initial : ∃ stmt, block[0]? = some stmt ∧ stmt.site = 68

theorem verified (layout : Layout p f body z) (ok : check p = true)
    (ready : readyClose p f v limit = true) : ∃ block, Verified p f body block := by
  simp only [check,layout.fn,layout.program,Option.any_some,Option.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨slot,block,wait,initial⟩ := ok
  simp only [readyClose,Bool.and_eq_true] at ready
  have source := ready.1.1.1.2
  simp only [Worker.Joint.Listener.accepts,Worker.Joint.Listener.layout,layout.program,
    EchoParent.signature,Option.any_some,Bool.and_eq_true,Option.any_eq_true,
    decide_eq_true_eq] at source
  obtain ⟨⟨⟨⟨⟨g,idx,⟨op,_⟩,_⟩,_⟩,result⟩,_⟩,seen⟩ := source
  refine ⟨block,?_,slot,⟨g,idx,?_⟩,?_,?_,wait,initial⟩
  · unfold resultSlot at result
    split at result <;> try contradiction
    rename_i d found
    simp only [Bool.and_eq_true] at result
    simp only [field,found,Option.any_some]
    exact result.1.1.2
  · unfold HostDispatch.metadata at op
    split at op <;> try contradiction
    assumption
  all_goals
    unfold Worker.Joint.Listener.closingSyntax at seen
    split at seen <;> try contradiction
    rename_i code
  · have found := congrArg (fun xs : Raw.Block => xs[0]?) code
    simp only [List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[1]?) code
    simp only [List.getElem?_drop] at found
    exact ⟨_,found⟩

#print axioms verified
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
