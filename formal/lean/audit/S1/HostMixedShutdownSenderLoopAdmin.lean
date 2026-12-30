import HostMixedShutdownSenderLoopStack

/-! The loop top, block pop and back edge carry the same integer
    and previous sample. The top alone can consume a clock tick. -/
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



theorem pop (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .block []::tail)
    (rest : Stack x tail) (facts : Facts f h x m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨_,hit,_,state,seen⟩ := move
  rw [atOp] at hit
  cases hit
  rw [Watch.check,atOp] at seen
  cases seen
  rw [Raw.step,atOp] at state
  rw [← state]
  refine arrive slot old rfl ?_ ?_ rest facts <;> rfl

theorem beginHead (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c) {first : Bool}
    (atOp : c.live.stack = .loop l .top first::tail)
    (ok : LoopOK l) (rest : Stack .done tail) (facts : Facts f h .ready m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨_,hit,go,state,seen⟩ := move
  rw [atOp] at hit
  cases hit
  rw [Watch.check,atOp] at seen
  cases seen
  simp only [Raw.step,atOp,dispatch,phaseStep] at go state
  split at go
  · contradiction
  rename_i paid
  rw [if_neg paid] at state
  rw [← state]
  refine arrive slot old rfl ?_ ?_ (.next ok.test (.head ok rest)) facts <;> rfl

theorem again (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .loop l .body false::tail)
    (ok : LoopOK l) (rest : Stack .done tail) (facts : Facts f h .ready m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨_,hit,_,state,seen⟩ := move
  rw [atOp] at hit
  cases hit
  rw [Watch.check,atOp] at seen
  cases seen
  rw [Raw.step,atOp] at state
  rw [← state]
  refine arrive slot old rfl ?_ ?_ (.top (first := false) ok rest) facts <;> rfl

#print axioms pop
#print axioms beginHead
#print axioms again
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
