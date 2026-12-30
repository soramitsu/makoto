import HostMixedShutdownSenderLoopSource
import HostMixedShutdownSenderLoopFacts

/-! Relate the verified code suffix to live slots and the watch.
    A return to service ends all sender-only prefixes. -/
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



structure LoopOK (l : Loop) : Prop where
  site : l.site = 1
  flag : l.cond = .Copy 5
  test : Flow .ready l.head .test
  iter : Flow .body l.body .ready

inductive Stack : Tag → Spine Block → Prop
  | done : Stack .done []
  | next {x y : Tag} {xs : Block} {tail : Spine Block}
      (code : Flow x xs y) (rest : Stack y tail) : Stack x (.block xs::tail)
  | top {l : Loop} {first : Bool} {tail : Spine Block}
      (ok : LoopOK l) (rest : Stack .done tail) : Stack .ready (.loop l .top first::tail)
  | head {l : Loop} {tail : Spine Block}
      (ok : LoopOK l) (rest : Stack .done tail) : Stack .test (.loop l .head false::tail)
  | body {l : Loop} {tail : Spine Block}
      (ok : LoopOK l) (rest : Stack .done tail) : Stack .ready (.loop l .body false::tail)

def Below (c : Config Block) := ∃ saved more, c.saved = saved::more ∧ saved.fid = 7

structure At (p : Schema.Program) (f : Func) (c : Config Block) (m : Mem) (h : Watch) : Prop where
  slot : p.fns[m.calls.live.fid]? = some f
  lower : Below c
  phase : ∃ x, Stack x c.live.stack ∧ Facts f h x m.calls.live.store

def Future (p : Schema.Program) (f : Func) (c : Config Block) (m : Mem) (h : Watch) :=
  c.live.fid = 5 → At p f c m h

theorem Below.shift (old : Below c) (same : c.saved = v.saved) : Below v := by
  unfold Below
  rw [← same]
  exact old

theorem arrive (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (id : u.calls.live.fid = m.calls.live.fid)
    (same : c.saved = v.saved) (atOp : v.live.stack = tail)
    (code : Stack x tail) (facts : Facts f h x u.calls.live.store) :
    Future p f v u h := by
  intro _
  exact ⟨by rw [id];exact slot,old.shift same,x,by rw [atOp];exact code,facts⟩

theorem ret (move : Event p g b c m h a v u r) (old : Below c)
    {arg : Option Schema.Operand} (atOp : c.live.stack = .block (⟨.Return arg,i,sp⟩::xs)::tail) :
    Future p f v u r := by
  intro actor
  obtain ⟨saved,more,prior,service⟩ := old
  obtain ⟨_,go,state,_⟩ := move.command atOp rfl
  simp only [plan] at go state
  split at go
  · contradiction
  rename_i ok
  simp only [ok,act,line,prior] at state
  rw [← state] at actor
  exact (show (7 : Nat) ≠ 5 by decide) (service.symm.trans actor) |>.elim

#print axioms Below.shift
#print axioms arrive
#print axioms ret
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
