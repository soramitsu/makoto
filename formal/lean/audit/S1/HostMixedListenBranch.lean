import HostMixedListenControl

/-! Use the decoded instructions and actual mixed evaluator to
    reach either branch for every permitted signed listener status. -/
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

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}

theorem more {next : Raw.Config Raw.Window} {a : Raw.Advice}
    {mark : Raw.Mark} {t : Machine.Memory obs} {finish : HostBox.Memory obs}
    (allowed : Reader.plain p = true)
    (effect : effectAt Raw.machine (Machine.engine obs) p r.parent s c.live.stack =
      .ok ⟨t,a,none⟩)
    (shape : Calls.shape p t.calls = true)
    (step : Raw.step Raw.machine p b a c = ⟨mark,.running,next⟩)
    (tail : Live Raw.machine (engine obs req.oracle) p r.parent b n next (parent req r t)
      z finish) :
    Live Raw.machine (engine obs req.oracle) p r.parent b (n+1) c (parent req r s) z finish := by
  have act := hostStep allowed effect req.oracle req.next
    (HostBox.start req r.parent r.frame).stock
  refine Live.more ⟨act,shape,?_,rfl⟩ ?_
  · change (Raw.step Raw.machine p b a c).status = _
    rw [step]
  · change Live _ _ _ _ _ _ (Raw.step Raw.machine p b a c).state _ _ _
    rw [step]
    exact tail

theorem decidePath (h : Context p req r x q addr cap) :
    Live Raw.machine (engine obs req.oracle) p r.parent (clock r x) 4
      (listener r x) (final req r x)
      (nested r x q (decide (descriptor x addr < 0)) 0) (memory req r x addr) := by
  obtain ⟨host,save,test,jump⟩ := effects h
  rw [(site h.first h.ready h.second).2] at host
  obtain ⟨a,b,c⟩ := h.typed
  rw [original h]
  refine more (s := configured r x) (t := updated r x (got r x addr)) h.plain host
    (h.shaped a) (listenStep h) ?_
  refine more (t := updated r x (stored r x addr)) h.plain save
    (h.shaped b) (copyStep p r x q) ?_
  refine more (t := updated r x (tested r x addr)) h.plain test
    (h.shaped c) (testStep p r x q) ?_
  exact more (t := updated r x (tested r x addr)) h.plain jump
    (h.shaped c) (branchStep p r x q _) (.here _ _)

theorem concatenate {left mid right : HostBox.Memory obs} {y : Raw.Config Raw.Window}
    (first : Live Raw.machine (engine obs o) p f b k c left y mid)
    (last : Live Raw.machine (engine obs o) p f b n y mid z right) :
    Live Raw.machine (engine obs o) p f b (n+k) c left z right := by
  induction first with
  | here => exact last
  | more step _ ih => exact .more step (ih last)

theorem success (h : Context p req r x q addr cap) (yes : 0 ≤ descriptor x addr) :
    Live Raw.machine (engine obs req.oracle) p r.parent (clock r x) 5
      (listener r x) (final req r x) (atStep r x q 4) (memory req r x addr) := by
  have prefixRun := decidePath h
  rw [decide_eq_false (Int.not_lt.mpr yes)] at prefixRun
  refine concatenate (n := 1) prefixRun ?_
  refine more (s := updated r x (tested r x addr)) (t := updated r x (tested r x addr))
    (a := {}) (mark := .pop) (next := atStep r x q 4) h.plain rfl
    (h.shaped h.typed.2.2) rfl (.here _ _)

#print axioms more
#print axioms decidePath
#print axioms concatenate
#print axioms success
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
