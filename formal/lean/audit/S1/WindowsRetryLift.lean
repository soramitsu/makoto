import GateFixedResult
import HostHeapBridge

/-! Exact lifting of the depth-three retry execution to the allocating
    entry. The program has no allocator declarations. Stock and cursor
    remain fixed throughout each recorded history, for any oracle. -/
namespace Makoto.S1.WindowsSource.Launch.Retry
open Schema Raw.Full HostLive HostReserve HostReserve.Bridge
open GateRaw GateRaw.Entry GateRaw.Entry.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

variable {bs : List UInt8} {p : Schema.Program} {h : Func}
    {obs : Obs} {world : World} {tape : Machine.Tape obs}
    {ctl : Raw.Config Raw.Window} {next steps fuel : Nat} {o : HostBox.Oracle}

def request (w : World) (tape : Machine.Tape obs) (next : Nat) (o : HostBox.Oracle)
    (steps fuel : Nat) : HostBox.Request obs :=
  ⟨6,[],⟨steps,3⟩,fuel,o,next,tape,w,Calls.noInput⟩

def stock (h : Func) (a : HostBox.Request obs) := (HostBox.start a h blank).stock

def Match (bs : List UInt8) (h : Func) (a : HostBox.Request obs)
    (out : Machine.Result Raw.Window obs) :=
  HostReserve.entry bs a = liftResult a.next (stock h a) out

theorem lift (read : Raw.decodeAll bs = some p) (none : absent p = true)
    (idx : p.fns[6]? = some h) (beginAt : Raw.beginAt Raw.machine p 6 = some ctl)
    (prepared : Calls.prepare p h [] = some blank) :
    Match bs h (request world tape next o steps fuel)
      (result p h 6 3 blank ctl world tape steps fuel) := by
  simp only [Match,HostReserve.entry,read,HostReserve.enter,request,idx,beginAt,prepared,
    if_neg (by decide : (3 : Nat) ≠ 0)]
  exact exactRun none

def Paid (bs : List UInt8) (h : Func) (a : HostBox.Request obs)
    (w : World) (tail : Machine.Tape obs) :=
  ∃ out, HostReserve.entry bs a = .success out ∧ out.value = number 0 .U8 ∧
    out.memory.host.world = w ∧ out.memory.host.tape = tail ∧
    out.memory.next = a.next ∧ out.memory.stock = stock h a ∧
    ∀ s ∈ out.history, s.next = a.next ∧ s.stock = stock h a

theorem paid {a : HostBox.Request obs} {out : Machine.Result Raw.Window obs}
    (eq : Match bs h a out) (done : Completed out (number 0 .U8) world tape) :
    Paid bs h a world tape := by
  obtain ⟨ans,rfl,value,clock,rest⟩ := done
  refine ⟨_,eq,value,clock,rest,rfl,rfl,?_⟩
  intro s mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl⟩

#print axioms lift
#print axioms paid
end Makoto.S1.WindowsSource.Launch.Retry
