import HostMixedShutdownWorkerRoundWorld

/-! The next receive uses the remaining length and the current
    buffer. Keep the returned status for both continuations. -/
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


def response (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) :=
  (w.data.host.tape 0 (EchoReceive.site x bs index)).val

def raw (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := HostLive.write (EchoReceive.space t index) 11 (some 4)
  (EchoReceive.output x bs index (response w x bs index))
def copy (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) := EchoReceive.put (raw w x bs index t) 12 (number (response w x bs index).status .I64)
def flag (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) :=
  EchoReceive.put (copy w x bs index t) 13 (bit (decide ((response w x bs index).status ≤ 0)))

structure ReadEffects (p : Schema.Program) (g : Func) (sp : Span) (w : Start) (x : Int) (bs : Host.Bytes) (index : Nat) (t : Store) : Prop where
  first : Machine.perform p (host w t) (.Let 10 EchoReceive.remaining) =
    .ok {data := host w (EchoReceive.space t index)}
  ask : Machine.perform p (host w (EchoReceive.space t index)) EchoReceive.kind = .ok {data := middle w x (raw w x bs index t)}
  keep : Machine.perform p (middle w x (raw w x bs index t)) (.Let 12 (.Use (.Copy 11))) =
    .ok {data := middle w x (copy w x bs index t)}
  compare : Machine.perform p (middle w x (copy w x bs index t)) (.Let 13 EchoReceive.stop) =
    .ok {data := middle w x (flag w x bs index t)}
  guard : Machine.perform p (middle w x (flag w x bs index t)) (.If (.Copy 13) [⟨.Break 0,15,sp⟩] []) =
    .ok {data := middle w x (flag w x bs index t),advice := {condition := decide ((response w x bs index).status ≤ 0)}}
  sized : typed p g (EchoReceive.space t index) = true
  original : (flag w x bs index t).locals[12]? = some (number (response w x bs index).status .I64)
  used : (flag w x bs index t).locals[5]? = some (number index .Usize)
  free : EchoReceive.Free (flag w x bs index t)
  typedRaw : typed p g (raw w x bs index t) = true
  typedCopy : typed p g (copy w x bs index t) = true
  typedFlag : typed p g (flag w x bs index t) = true

theorem effects (h : Layout p g body sp b x y w)
    (tested : statusTypes p = true) (state : State p g x y t bs index n) :
    ReadEffects p g sp w x bs index t := by
  have input := state.round.toInputsOK
  obtain ⟨recv,done,_⟩ := EchoReceive.receive h.who input w.data.host.world w.data.host.tape
  have before : EchoReceive.Free (raw w x bs index t) :=
    EchoReceive.freeAfter (input.toFree.put 10 (EchoReceive.numberFree ..)) done
  have afterCopy : EchoReceive.Free (copy w x bs index t) := before.put 12 (EchoReceive.numberFree ..)
  have read : (raw w x bs index t).locals[11]? = some (number (response w x bs index).status .I64) := done.status
  have copied : (copy w x bs index t).locals[12]? = some (number (response w x bs index).status .I64) :=
    EchoReceive.putAt before (by decide) _
  have stop : (flag w x bs index t).locals[13]? = some (bit (decide ((response w x bs index).status ≤ 0))) :=
    EchoReceive.putAt afterCopy (by decide : 13 ≤ 16) _
  have decl := h.point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,buf⟩,_⟩,spaceAt⟩,_⟩,dst⟩,_⟩,_⟩ := decl
  simp only [statusTypes,h.point.receive.worker,Option.any_some,Bool.and_eq_true] at tested
  have room : typed p g (EchoReceive.space t index) = true :=
    localWrite (v := number (4096-index : Nat) .Usize) state.fit spaceAt
      (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  have len : bs.length = 4096 := by
    simpa [HostBuffers.integers] using input.ready.sized
  have written : typed p g (raw w x bs index t) = true := by
    apply done.typed room
    · intro d slot
      simp only [resultSlot,slot,Bool.and_eq_true,decide_eq_true_eq] at dst
      exact dst.1.1.2
    intro j d eq slot
    cases eq
    simp only [EchoReceive.localType,slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at buf
    exact .inr (by rw [buf.2,len])
  have fitsCopy : typed p g (copy w x bs index t) = true := localWrite written tested.1
    (Static.hasFits (by rfl) (Static.widen (done.statusHas p)))
  refine ⟨EchoReceive.ordinary h.who rfl (EchoReceive.makeSpace g input),recv,
    EchoReceive.ordinary h.who rfl (EchoReceive.copyStatus g before read),
    EchoReceive.ordinary h.who rfl (EchoReceive.test g afterCopy copied),
    EchoReceive.ordinary h.who rfl (EchoReceive.choose g stop [⟨.Break 0,15,sp⟩] []),
    room,(EchoReceive.putOther (by decide : 13 ≠ 12)).trans copied,?_,
    afterCopy.put 13 (EchoReceive.bitFree ..),
    written,fitsCopy,localWrite fitsCopy tested.2 (Static.hasFits (by rfl) .bit)⟩

  unfold flag copy
  rw [EchoReceive.putOther (by decide : 13 ≠ 5),EchoReceive.putOther (by decide : 12 ≠ 5)]
  exact (done.other 5 (by decide) (by decide)).trans
    ((EchoReceive.putOther (by decide : 10 ≠ 5)).trans input.used)


#print axioms effects
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
