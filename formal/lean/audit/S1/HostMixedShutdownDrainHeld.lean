import HostMixedShutdownWritebackSearch
import HostMixedShutdownWorkerRoundRepeat

/-! Carry the outer round and the worker's close and receive
    reservations while one buffer is drained frame by frame. -/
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

def watch (rounds used : Nat) : Watch :=
  ⟨[.seen (.drain used),.seen (.receive (rounds-1))],[[]]⟩

structure Held (x y got : Int) (n : Nat) (t : Store) : Prop where
  reserved : Finish.Reserved x y t
  reusable : Rounds.Reusable t
  rounds : t.locals[6]? = some (number n .U64)
  bound : n ≤ 1000000
  signed : Raw.Data.inRange .I64 x = true
  received : t.locals[16]? = some (number got .U64)
  valid : Raw.Data.inRange .U64 got = true

theorem Held.write {i : Nat} (held : Held x y got n t)
    (slot : i = 4 ∨ i = 5 ∨ 17 ≤ i ∧ i ≤ 32) (v : Raw.Full.Value) :
    Held x y got n (put t i v) :=
  ⟨held.reserved.write (by omega) v,held.reusable.write (by omega) v,
    (putOther (by omega : i ≠ 6)).trans held.rounds,held.bound,held.signed,
    (putOther (by omega : i ≠ 16)).trans held.received,held.valid⟩

theorem Held.measured (held : Held x y got n t) (u : Nat) :
    Held x y got n (EchoFrameCall.measured t u) := by
  have ok := (held.write (i := 20) (by decide) (number 0 .Usize)).write
    (i := 21) (by decide) (number u .Usize)
  exact ⟨held.reserved.range u,held.reusable.range u,ok.rounds,held.bound,held.signed,
    ok.received,held.valid⟩

theorem Held.parsed (held : Held x y got n t) (u k : Nat) :
    Held x y got n (EchoFrameCall.returned t u k) :=
  ((held.write (i := 19) (by decide) _).measured u).write (by decide) _

theorem Held.restored (held : Held x y got n t) (record : Raw.Full.Value) (sent : Nat) :
    Held x y got n (EchoFrameCall.restored t record sent) :=
  ((held.write (i := 26) (by decide) _).write (i := 26) (by decide) record).write (by decide) _

theorem Held.round (held : Held x y got n t) (slots : Slots t)
    (ready : EchoBuffer.Ready xs u) (array : t.locals[4]? = some (EchoParse.input xs))
    (used : t.locals[5]? = some (number u .Usize)) :
    EchoStart.Round t x (EchoReceive.bytes xs) u n := by
  refine ⟨⟨slots.toFree,held.reserved.socket,held.signed,?_,used,?_,
    held.reusable.slot,held.reusable.tickets⟩,held.rounds,held.bound⟩
  · rw [EchoReceive.encode_bytes ready.bytes]
    exact array
  rw [EchoReceive.integers_bytes ready.bytes]
  exact ready

#print axioms Held.write
#print axioms Held.measured
#print axioms Held.parsed
#print axioms Held.restored
#print axioms Held.round
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
