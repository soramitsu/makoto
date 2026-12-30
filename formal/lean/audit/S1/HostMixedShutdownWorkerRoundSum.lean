import HostMixedShutdownWorkerRoundRead

/-! The amount in a positive reply fits the remaining capacity.
    The new used length includes the bytes retained from earlier reads. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


open EchoReceive (putAt)

def count (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) := (response w x bs index).status.toNat
def amount (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := put (flag w x bs index t) 14 (number (count w x bs index) .Usize)
def sum (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := put (amount w x bs index t) 15 (number (index + count w x bs index : Nat) .Usize)
def filled (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := put (sum w x bs index t) 5 (number (index + count w x bs index : Nat) .Usize)
def got (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := put (filled w x bs index t) 16 (number (count w x bs index) .U64)

structure Counted (p : Schema.Program) (g : Func) (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) : Prop where
  cast : Machine.perform p (middle w x (flag w x bs index t)) (.Let 14 (.Cast (.Copy 12) .Usize false)) =
    .ok {data := middle w x (amount w x bs index t)}
  add : Machine.perform p (middle w x (amount w x bs index t)) (.Let 15 EchoReceive.total) =
    .ok {data := middle w x (sum w x bs index t)}
  assign : Machine.perform p (middle w x (sum w x bs index t)) (.Assign ⟨5,[]⟩ (.Copy 15)) =
    .ok {data := middle w x (filled w x bs index t)}
  last : Machine.perform p (middle w x (filled w x bs index t)) (.Let 16 (.Cast (.Copy 12) .U64 false)) =
    .ok {data := middle w x (got w x bs index t)}
  typedAmount : typed p g (amount w x bs index t) = true
  typedSum : typed p g (sum w x bs index t) = true
  typedFill : typed p g (filled w x bs index t) = true
  typedGot : typed p g (got w x bs index t) = true
  clear : EchoFrameCall.Clear (got w x bs index t)

theorem counted (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (state : State p g x y t bs index n)
    (eff : ReadEffects p g sp w x bs index t) (tested : extentTypes p = true)
    (yes : 0 < (response w x bs index).status) : Counted p g w x bs index t := by
  obtain ⟨_,_,seen⟩ := EchoReceive.receive h.who state.round.toInputsOK w.data.host.world w.data.host.tape
  have hi : (response w x bs index).status ≤ 4096 - (index : Nat) := seen.status.2
  have fits := state.round.ready.fits
  have bounds : 0 < (response w x bs index).status ∧ (response w x bs index).status ≤ 4096 := by omega
  have within : index + count w x bs index ≤ 4096 := by unfold count;omega
  have first : EchoReceive.Free (amount w x bs index t) := eff.free.put 14 (EchoReceive.numberFree ..)
  have next : EchoReceive.Free (sum w x bs index t) := first.put 15 (EchoReceive.numberFree ..)
  have last : EchoReceive.Free (filled w x bs index t) := next.put 5 (EchoReceive.numberFree ..)
  have original : (amount w x bs index t).locals[5]? = some (number index .Usize) :=
    (putOther (by decide : 14 ≠ 5)).trans eff.used
  have copy14 : (amount w x bs index t).locals[14]? = some (number (count w x bs index) .Usize) :=
    putAt eff.free (by decide) _
  have copy15 : (sum w x bs index t).locals[15]? = some (number (index + count w x bs index : Nat) .Usize) :=
    putAt first (by decide) _
  have status : (filled w x bs index t).locals[12]? = some (number (response w x bs index).status .I64) := by
    unfold filled sum amount
    rw [putOther (by decide : 5 ≠ 12),putOther (by decide : 15 ≠ 12),putOther (by decide : 14 ≠ 12)]
    exact eff.original
  have decl := h.point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨_,usedAt⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := decl
  simp only [extentTypes,h.point.receive.worker,Option.any_some,Bool.and_eq_true] at tested
  have a : typed p g (amount w x bs index t) = true := localWrite eff.typedFlag tested.1
    (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  have d : typed p g (sum w x bs index t) = true := localWrite a tested.2
    (Static.hasFits (by rfl) (.number (EchoReceive.extent within)))
  have e : typed p g (filled w x bs index t) = true := localWrite d usedAt
    (Static.hasFits (by rfl) (.number (EchoReceive.extent within)))
  have final : typed p g (got w x bs index t) = true := localWrite e point.got
    (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  refine ⟨EchoReceive.ordinary h.who rfl
      (EchoReceive.cast g eff.free eff.original bounds (by decide : 14 ≤ 16) (.inl rfl)),
    EchoReceive.ordinary h.who rfl (EchoReceive.add g first original copy14 within),
    EchoReceive.assignment h.who next copy15,
    EchoReceive.ordinary h.who rfl
      (EchoReceive.cast g last status bounds (by decide : 16 ≤ 16) (.inr rfl)),
    a,d,e,final,last.put 16 (EchoReceive.numberFree ..),?_⟩
  simp only [typed,Bool.and_eq_true,beq_iff_eq] at final
  rw [final.1,h.point.width]
  decide


#print axioms counted
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
