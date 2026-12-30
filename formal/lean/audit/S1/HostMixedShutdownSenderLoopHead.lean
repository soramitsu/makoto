import HostMixedShutdownSenderLoopStack

/-! The count and request read by a taken sender guard are the
    two usize operands of the immediately preceding comparison. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}



theorem observed (facts : Facts f h .test m.calls.live.store) :
    ∃ n len prev rest, Slots m.calls.live.store n len ∧ h.here = prev::rest ∧
      prev.next (.send n len) = true ∧ read m.calls.live.store 5 1 (.Copy 5) = some (.send n len) := by
  cases facts with
  | test slots next found =>
    obtain ⟨prev,rest,top,progress⟩ := next
    exact ⟨_,_,prev,rest,slots,top,progress,found⟩

theorem head (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .loop l .head false::tail)
    (ok : LoopOK l) (rest : Stack .done tail) (facts : Facts f h .test m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨actor,hit,go,state,seen⟩ := move
  simp only [atOp,effectAt,ok.flag] at hit
  obtain ⟨id,same⟩ := branchStep hit
  simp only [Raw.step,dispatch,atOp,phaseStep] at go state
  split at go
  · contradiction
  rename_i pass
  rw [if_neg pass] at state
  split at state
  · rename_i yes
    obtain ⟨n,len,prev,more,slots,top,progress,found⟩ := observed facts
    simp only [Watch.check,atOp,actor,ok.flag,ok.site,yes,top,found,progress,guard,ite_true,
      Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at seen
    rw [← state,← seen]
    refine arrive slot old id ?_ ?_ (.next ok.iter (.body ok rest)) ?_
    · rfl
    · rfl
    rw [same]
    exact .body slots ⟨more,by simp [Watch.take,top]⟩
  rw [← state]
  refine arrive slot old id ?_ ?_ rest .done <;> rfl

#print axioms observed
#print axioms head
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
