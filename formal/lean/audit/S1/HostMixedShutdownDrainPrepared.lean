import HostMixedShutdownDrainStep

/-! Every later frame uses the current buffer and accumulated
    count. Copying and testing the parser result preserves the
    facts required by the next send, receive and end-of-round lock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch)
open EchoReceive (put putOther)
open EchoWriteback (Entry Slots atSlot)
variable {p : Schema.Program} {g f frame sender shift : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n u sent acc tick : Nat} {x y got : Int} {xs ys : List Int}
    {h : Calls.State} {s t out : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {sp lo hi : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {d : Config} {bs : List UInt8}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {base : Mutex.Start}
local notation "calls" => base.data.host.calls
local notation "under" => base.ctrl.saved

def lengthAt (s : Store) (u k : Nat) :=
  put (EchoFrameCall.returned s u k) 23 (number k .Usize)

def short (s : Store) (u k : Nat) :=
  put (lengthAt s u k) 24 (bit (decide (k = 0)))

def wide (s : Store) (u k : Nat) :=
  put (short s u k) 25 (bit (decide (k = EchoBuffer.overflow)))

def fresh (s : Store) (u k : Nat) :=
  put (wide s u k) 26 EchoSend.fresh

theorem shortHeld (held : Held x y got n s) : Held x y got n (short s u k) :=
  ((held.parsed u k).write (i := 23) (by decide) _).write (by decide) _

theorem wideHeld (held : Held x y got n s) : Held x y got n (wide s u k) :=
  (shortHeld held).write (by decide) _

theorem shortInitial (input : EchoFrameCall.Start s x xs u acc) :
    EchoFrameCall.Start (short s u k) x xs u acc := by
  have same (i : Nat) (lt : i < 19) : (short s u k).locals[i]? = s.locals[i]? :=
    (putOther (by omega : 24 ≠ i)).trans ((putOther (by omega : 23 ≠ i)).trans
      (EchoFrameCall.same i lt))
  exact ⟨((input.lent.1.put 22 (EchoReceive.numberFree ..)).put 23
    (EchoReceive.numberFree ..)).put 24 (EchoReceive.bitFree ..),
    (same 0 (by decide)).trans input.socket,(same 4 (by decide)).trans input.array,
    (same 5 (by decide)).trans input.used,(same 17 (by decide)).trans input.previous,
    (same 18 (by decide)).trans input.running,input.ready,input.bound⟩

theorem lengthSlot (input : EchoFrameCall.Start s x xs u acc) :
    (lengthAt s u k).locals[23]? = some (number k .Usize) :=
  atSlot (input.lent.1.put 22 (EchoReceive.numberFree ..)) (by decide) _

theorem wideSlots (input : EchoFrameCall.Start s x xs u acc) :
    Slots (wide s u k) := (shortInitial input).toSlots.put _ (EchoReceive.bitFree ..)

theorem choice (input : EchoFrameCall.Start s x xs u acc) (matchSize : k = EchoBuffer.first xs u)
    (pos : 0 < k) (normal : k ≠ EchoBuffer.overflow) :
    EchoFrameCall.Decision s (fresh s u k) xs u k := by
  have same (i : Nat) (lt : i < 19) :
      (fresh s u k).locals[i]? = (EchoFrameCall.returned s u k).locals[i]? :=
    (putOther (by omega : 26 ≠ i)).trans ((putOther (by omega : 25 ≠ i)).trans
      ((putOther (by omega : 24 ≠ i)).trans (putOther (by omega : 23 ≠ i))))
  have keep (i : Nat) (lt : i < 19) : (fresh s u k).locals[i]? = s.locals[i]? :=
    (same i lt).trans (EchoFrameCall.same i lt)
  refine ⟨⟨(wideSlots input).put _ EchoFrameCall.freshFree,fun i lt => same i (by omega),?_,
    ?_,fun _ _ => atSlot (wideSlots input) (by decide) _,?_⟩,fun i lt => keep i (by omega),matchSize⟩
  · rw [decide_eq_false normal]
    exact (keep 18 (by decide)).trans input.running
  · exact (putOther (by decide : 26 ≠ 23)).trans ((putOther (by decide : 25 ≠ 23)).trans
      ((putOther (by decide : 24 ≠ 23)).trans (lengthSlot input)))
  intro bad
  exact (bad.elim (Nat.ne_of_gt pos) normal).elim

#print axioms shortHeld
#print axioms wideHeld
#print axioms shortInitial
#print axioms lengthSlot
#print axioms wideSlots
#print axioms choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
