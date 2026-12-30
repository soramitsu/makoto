import HostMixedShutdownSource

/-! Read the wait loop from the parent that owns both handles.
    The listener check already fixes the two drops and the return.
    Recover their actual spans and all six spans in the wait body. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Source
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {z : Shutdown.Spans}

def decode : Option Stmt → Option Shutdown.Spans
  | some ⟨.While [] (.Const (.Bool true)) [] []
      [⟨.Call (some 46) (.Fn 22) [.Shared ⟨17,[.Deref]⟩] [],68,request⟩,
       ⟨.Let 47 (.Binary .Ge (.Copy 46) (.Copy 22)),69,compare⟩,
       ⟨.If (.Copy 47) [⟨.Break 0,71,leave⟩] [],70,branch⟩,
       ⟨.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,park⟩,
       ⟨.Let 49 (.Use (.Copy 48)),73,copy⟩] _,67,_⟩ =>
    some ⟨request,compare,branch,leave,park,copy⟩
  | _ => none

def check (p : Schema.Program) : Bool :=
  p.fns[10]?.any fun f =>
    Worker.Joint.Listener.accepts p f && field f 45 (.Int .I64) &&
    EchoCounter.accepts p && Listener.Positive.declaration p &&
    field f 46 (.Int .U64) && field f 47 .Bool && field f 48 (.Int .I64) &&
    field f 49 (.Int .I64) && decide (f.ret = .Int .U8) &&
    EchoClose.dropSlot f 17 == some 17 && EchoClose.dropSlot f 12 == some 12 &&
    f.body.any fun body => (decode body[24]?).isSome

theorem entry (ok : decode body[24]? = some z) :
    ∃ bound loc, body[24]? =
      some ⟨.While [] (.Const (.Bool true)) [] [] (Shutdown.code z) bound,67,loc⟩ := by
  unfold decode at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,by assumption⟩

theorem drops (ok : Worker.Joint.Listener.accepts p f = true) (program : f.body = some body) :
    ∃ first second last,
      body[25]? = some ⟨.Drop ⟨17,[]⟩,74,first⟩ ∧
      body[26]? = some ⟨.Drop ⟨12,[]⟩,75,second⟩ ∧
      body[27]? = some ⟨.Return (some (.Const (.Int "0" .U8))),76,last⟩ := by
  have tail := (Bool.and_eq_true_iff.mp ok).2
  rw [program,Option.any_some] at tail
  unfold Worker.Joint.Listener.closingSyntax at tail
  split at tail <;> try contradiction
  rename_i suffix
  have get (i : Nat) := congrArg (fun xs : Raw.Block => xs[i]?) suffix
  simp only [List.getElem?_drop] at get
  exact ⟨_,_,_,get 3,get 4,get 5⟩

theorem verified (ok : check p = true) (fn : p.fns[10]? = some f)
    (program : f.body = some body) :
    ∃ z, Shutdown.Layout p f body z ∧ Worker.Joint.Listener.accepts p f = true ∧
      field f 45 (.Int .I64) = true := by
  simp only [check,fn,program,Option.any_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨close,saved⟩,req⟩,delay⟩,word⟩,flag⟩,result⟩,copy⟩,out⟩,atom⟩,mutex⟩,z,seen⟩ := ok
  exact ⟨z,⟨req,delay,word,flag,result,copy,out,atom,mutex,program,entry seen,drops close program⟩,
    close,saved⟩

theorem checked (ok : check p = true) :
    ∃ f body z, p.fns[10]? = some f ∧ f.body = some body ∧ Shutdown.Layout p f body z ∧
      Worker.Joint.Listener.accepts p f = true ∧ field f 45 (.Int .I64) = true := by
  obtain ⟨f,fn,checks⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨body,program,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp checks).2
  obtain ⟨z,layout,close,copy⟩ := verified ok fn program
  exact ⟨f,body,z,fn,program,layout,close,copy⟩

theorem complete (fn : p.fns[10]? = some f) (layout : Shutdown.Layout p f body z)
    (close : Worker.Joint.Listener.accepts p f = true) (copy : field f 45 (.Int .I64) = true) :
    check p = true := by
  obtain ⟨bound,loc,site⟩ := layout.entry
  simp only [check,fn,Option.any_some,close,copy,layout.request,layout.delay,layout.word,
    layout.flag,layout.result,layout.copy,layout.output,layout.atomic,layout.mutex,layout.bodyAt,site]
  rfl

#print axioms entry
#print axioms drops
#print axioms verified
#print axioms checked
#print axioms complete
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Source
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
