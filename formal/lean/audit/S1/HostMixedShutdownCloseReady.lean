import HostMixedShutdownCloseRun
import HostMixedShutdownSource
import HostMixedPollingReadyClose

/-! Hand the exact waiting continuation to the final loop proof.
    Only the declaration of the saved status remains to check once
    its loop layout and the site 65 call have been identified. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Close
open Mutex.Accept
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd : Int}
    {cap total : Nat} {v w : Mutex.Start} {z : Shutdown.Spans} {a : Listener.Positive.Limit}

theorem waitCode (layout : Shutdown.Layout p f body z) :
    waiting body[24]? = some (Shutdown.code z) := by
  obtain ⟨bound,loc,site⟩ := layout.entry
  rw [site]
  rfl

theorem checked (layout : Shutdown.Layout p f body z) (fn : p.fns[10]? = some f)
    (copy : field f 45 (.Int .I64) = true) : check p = true := by
  simp only [check,fn,Option.any_some,copy,layout.bodyAt,waitCode layout]
  rfl

theorem site (bodyAt : f.body = some body)
    (close : Worker.Joint.Listener.accepts p f = true) : closeSite p f body = true := by
  obtain ⟨source,syntaxAt⟩ := Bool.and_eq_true_iff.mp close
  simp only [Worker.Joint.Listener.layout,EchoParent.signature,Bool.and_eq_true,
    Option.any_eq_true,decide_eq_true_eq] at source
  obtain ⟨⟨⟨⟨g,idx,⟨op,_⟩,_⟩,_⟩,_⟩,_⟩ := source
  have host := (HostDispatch.metadataIff.mp op).1
  rw [bodyAt,Option.any_some] at syntaxAt
  unfold Worker.Joint.Listener.closingSyntax at syntaxAt
  split at syntaxAt <;> try contradiction
  rename_i code
  have word := congrArg (fun xs : Raw.Block => xs[0]?) code
  simp only [List.getElem?_drop] at word
  simp only [closeSite,close,Worker.Joint.Listener.close,Machine.marked,HostReserve.marked,
    HostBox.marked,idx,Option.bind_some,host,word]
  rfl

theorem Reached.ready (done : Reached p f body a v w) (layout : Shutdown.Layout p f body z)
    (live : Count p f (store w) fd cap total) (held : Shutdown.rights v)
    (bounds : 0 < cap ∧ cap ≤ total ∧ total < 2^64) :
    Shutdown.Ready p f body z w fd cap total := by
  obtain ⟨block,src,ctrl⟩ := done.control
  rw [waitCode layout,Option.some.injEq] at src
  subst block
  refine ⟨⟨done.base,live,?_,bounds⟩,ctrl⟩
  unfold Shutdown.rights
  rw [done.aux]
  exact held

#print axioms waitCode
#print axioms checked
#print axioms site
#print axioms Reached.ready
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Close
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
