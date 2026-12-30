import HostMixedListenBranch

/-! A failed listener prints the checked diagnostic and line ending.
    Preserve both print sites and discharge the real return checks of
    the ordinary machine, including the last ownership check. -/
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

theorem noOwners (h : EchoParent.Clean s₀) : Calls.seen [] 0 s₀.locals = [] := by
  simp only [Calls.seen,List.flatMap_eq_nil_iff]
  intro e inside
  obtain ⟨v,i⟩ := e
  have found : s₀.locals[i]? = some v := List.mem_zipIdx_iff_getElem?.mp inside
  exact h.owners i v found

theorem finish (h : Context p req r x q addr cap) :
    (engine obs req.oracle).finish p r.parent (memory req r x addr) (number 1 .U8) = true := by
  have ret := of_decide_eq_true (Bool.and_eq_true_iff.mp h.fields).2
  change Calls.finish p (Machine.put (receive r x) (tested r x addr)) (number 1 .U8) = true
  simp only [Calls.finish,Machine.put,receive,List.map_nil,List.append_nil,
    noOwners h.clean.2.2,List.isEmpty_nil,h.first.shape.caller,ret]
  rw [numberLive]
  rfl

theorem printStep (h : Context p req r x q addr cap) :
    Raw.step Raw.machine p (clock r x) {} (nested r x q true 0) =
      ⟨.next,.running,nested r x q true 1⟩ := by
  have decl := h.text
  simp only [leaf,Option.any_eq_true,Option.isNone_iff_eq_none] at decl
  obtain ⟨g,slot,fn⟩ := decl
  have free : ¬ (elapsed r x+4+0+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨EchoParent.failure q.failed,0⟩ =
      some (⟨.Call none (.Fn 3) EchoParent.textArgs [],8,q.failed.print⟩,
        ⟨EchoParent.failure q.failed,1⟩) := rfl
  simp only [Raw.step,nested,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,ite_true,free,Raw.plan,Raw.invoke,slot,fn]
  rfl

theorem lineStep (h : Context p req r x q addr cap) :
    Raw.step Raw.machine p (clock r x) {} (nested r x q true 1) =
      ⟨.next,.running,nested r x q true 2⟩ := by
  have decl := h.line
  simp only [leaf,Option.any_eq_true,Option.isNone_iff_eq_none] at decl
  obtain ⟨g,slot,fn⟩ := decl
  have free : ¬ (elapsed r x+4+1+1 > (clock r x).steps) := by unfold clock;dsimp;omega
  have fetch : Raw.machine.fetch ⟨EchoParent.failure q.failed,1⟩ =
      some (⟨.Call none (.Fn 4) [] [],9,q.failed.line⟩,⟨EchoParent.failure q.failed,2⟩) := rfl
  simp only [Raw.step,nested,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,ite_true,free,Raw.plan,Raw.invoke,slot,fn]
  rfl

theorem failedPath (h : Context p req r x q addr cap) (no : descriptor x addr < 0) :
    Live Raw.machine (engine obs req.oracle) p r.parent (clock r x) 6
      (listener r x) (final req r x) (nested r x q true 2) (memory req r x addr) := by
  have path := decidePath h
  rw [decide_eq_true no] at path
  let s := tested r x addr
  let w := Host.charge .listen x.answer.memory.world
  let rs := Machine.tail x.answer.memory.tape
  have first := (EchoParent.printed (s := s) (w := w) (rs := rs) h.caller h.print).2
  have last := (EchoParent.printed (s := s) (w := w) (rs := rs) h.caller h.newline).2
  have typed := h.shaped h.typed.2.2
  refine concatenate (n := 2) path ?_
  refine more (s := updated r x s) (t := updated r x s) h.plain first typed (printStep h) ?_
  exact more (t := updated r x s) h.plain last typed (lineStep h) (.here _ _)

#print axioms noOwners
#print axioms finish
#print axioms printStep
#print axioms lineStep
#print axioms failedPath
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
