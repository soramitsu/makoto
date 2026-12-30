import HostMixedShutdownWritebackAfter

/-! A search can start again from either paid endpoint and rewind
    to the original send receipt. Both states retain the real world,
    charged host operation and consumed tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {credit : Raw.EchoBudget.Tokens}
open EchoReceive (put putOther)
open EchoWriteback (Entry Counted Slots atSlot)
open Nested.After (fetched)
variable {shift : Func} {start leave : Span}
variable {tick : Nat} {mid out : Store} {base : Mutex.Start}

theorem Follow.caller
    (follow : Follow p shift b saved body inner h conn s mid out xs tick n k sent acc view d) :
    d.live.fid = 7 ∧ d.saved = saved := by
  rcases follow with ⟨_,rfl,_,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,rfl,_,_⟩
  · exact ⟨rfl,rfl⟩
  unfold Slide.resume
  split <;> exact ⟨rfl,rfl⟩

theorem Follow.before
    (follow : Follow p shift b saved body inner h conn s mid out xs tick n k sent acc view d)
    (who : EchoReceive.Caller p g h)
    (path : Passage p g b (returned saved body inner tick) (data h s z) d (data h out z)) :
    ∃ steps, Before p g b steps
      (WorkerTurn.install base (returned saved body inner tick) (data h s z))
      (WorkerTurn.install base d (data h out z)) := by
  obtain ⟨steps,edge,rank⟩ := path
  exact ⟨steps,edge,who.fn,follow.caller.1.symm,rfl,fun _ _ => rfl,
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..).symm) (Nat.add_le_add_right rank 1)⟩

theorem Follow.slots
    (follow : Follow p shift b saved body inner h conn s mid out xs tick n k sent acc view d)
    (counted : EchoWriteback.Counted s mid xs n k sent acc) :
    Slots out ∧ out.locals[17]? = some (number (acc+sent : Nat) .U64) ∧
    out.locals[18]? = some (bit (decide (sent < k))) ∧
    ∀ i, i < 17 → i ≠ 4 → i ≠ 5 → out.locals[i]? = s.locals[i]? := by
  rcases follow with ⟨_,_,rfl,_⟩|⟨rfl,_,_,_,_,_,done,_,_,_,_,_,rfl,_⟩
  · exact ⟨counted.toSlots,counted.total,counted.stopped,fun i lt _ _ => counted.before i lt⟩
  rw [decide_eq_false (Nat.lt_irrefl _)]
  refine ⟨done.toSlots.put _ (EchoReceive.bitFree ..),
    (putOther (by decide : 19 ≠ 17)).trans done.counter,
    (putOther (by decide : 19 ≠ 18)).trans done.running,?_⟩
  intro i lt ne4 ne5
  exact (putOther (by omega : 19 ≠ i)).trans (done.before i lt ne4 ne5)

#print axioms Follow.caller
#print axioms Follow.before
#print axioms Follow.slots
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
