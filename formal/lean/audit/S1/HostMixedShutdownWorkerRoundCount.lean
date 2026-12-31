import HostMixedShutdownWorkerRoundGate

/-! Execute the counter increment and capacity test for an arbitrary
    current round. The comparison reads the worker's actual used length. -/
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

def full (body : EchoStart.Body) : Raw.Block := [⟨.Break 0,9,body.loop.breakSpan⟩]
def testing (body : EchoStart.Body) (u : Nat) :=
  .block (⟨if u = 4096 then full body else [],0⟩ : Raw.Window) :: body.inside 4

theorem advance (h : Layout p g body sp b x y w)
    (s : State p g x y t bs index n) (more : n < 1000000) (room : tick+54 ≤ b.steps) :
    Segment p g b 4 (cursor w.ctrl.saved (tick+27) (body.inside 0))
      (after w x (EchoStart.guarded t n)) (cursor w.ctrl.saved (tick+31) (testing body index))
      (after w x (EchoStart.tested t index n)) ∧
    State p g x y (EchoStart.tested t index n) bs index (n+1) := by
  let line := fun i => cursor w.ctrl.saved (tick+27+i) (body.inside i)
  have guardedAt := s.guarded h.point
  have h7 := guardedAt.round.toFree
  have h8 := EchoStart.preserve guardedAt.round.toInputsOK (i := 8) (by decide) (by decide)
    (EchoReceive.numberFree (n+1 : Nat) .U64)
  have h6 := EchoStart.preserve h8 (i := 6) (by decide) (by decide)
    (EchoReceive.numberFree (n+1 : Nat) .U64)
  have fit : Raw.Data.inRange .U64 (n+1 : Nat) = true := by
    apply (Raw.Full.rangeEq ..).mpr
    change 0 ≤ ((n+1 : Nat) : Int) ∧ ((n+1 : Nat) : Int) < 2^64
    omega
  have inc := localWrite (v := number (n+1 : Nat) .U64) guardedAt.fit h.point.increment
    (Static.hasFits (by rfl) (.number fit))
  have count := localWrite (v := number (n+1 : Nat) .U64) inc h.point.round
    (Static.hasFits (by rfl) (.number fit))
  have valid : typed p g (EchoStart.tested t index n) = true :=
    localWrite (v := bit (decide (index = 4096))) count h.point.atEnd (Static.hasFits (by rfl) .bit)
  have n8 : (EchoStart.bumped t n).locals[8]? = some (number (n+1 : Nat) .U64) := putAt h7 (by decide) _
  have i9 : (EchoStart.tested t index n).locals[9]? = some (bit (decide (index = 4096))) :=
    putAt h6.toFree (by decide) _
  have a : Segment p g b 1 (line 0) (after w x (EchoStart.guarded t n))
      (line 1) (after w x (EchoStart.bumped t n)) :=
    flat (pc := 5) (k := .Let 8 EchoStart.addOne) (sp := body.loop.incSpan) rfl (by decide)
      (by omega) (h.during guardedAt.fit _ _) (EchoReceive.ordinary h.who rfl
        (EchoStart.increment g h7 guardedAt.round.rounds more)) rfl
  have d : Segment p g b 1 (line 1) (after w x (EchoStart.bumped t n))
      (line 2) (after w x (EchoStart.counted t n)) :=
    flat (pc := 6) (k := .Assign ⟨6,[]⟩ (.Copy 8)) (sp := body.loop.assignSpan) rfl (by decide)
      (by omega) (h.during inc _ _)
      (EchoStart.assignRounds (n := n+1) h.who h.point.writable h8.toFree n8) rfl
  have e : Segment p g b 1 (line 2) (after w x (EchoStart.counted t n))
      (line 3) (after w x (EchoStart.tested t index n)) :=
    flat (pc := 7) (k := .Let 9 EchoStart.full) (sp := body.loop.checkSpan) rfl (by decide)
      (by omega) (h.during count _ _)
      (EchoReceive.ordinary h.who rfl (EchoStart.filled g h6.toFree h6.used)) rfl
  have next : Segment p g b 1 (line 3) (after w x (EchoStart.tested t index n))
      (cursor w.ctrl.saved (tick+31) (testing body index)) (after w x (EchoStart.tested t index n)) := by
    apply instruction (pc := 8) (k := EchoStart.test body.loop.breakSpan) (sp := body.loop.ifSpan)
      rfl (by decide) (by omega) (h.during valid _ _)
      (EchoReceive.ordinary h.who rfl (EchoStart.branchBit g i9 body.loop.breakSpan)) rfl
    by_cases b : index = 4096
    · rw [decide_eq_true b,testing,if_pos b]
      exact ⟨rfl,rfl⟩
    rw [decide_eq_false b,testing,if_neg b]
    exact ⟨rfl,rfl⟩
  have testedAt := EchoStart.enter (w := w.data.host.world) (rs := w.data.host.tape)
    h.who h.point.writable s.round more body.loop.breakSpan
  refine ⟨a.chain (d.chain (e.chain next)),testedAt.2.1,?_,valid⟩
  unfold EchoStart.tested EchoStart.counted EchoStart.bumped EchoStart.guarded
  repeat' apply Reserved.write _ (by decide)
  exact s.reserved

#print axioms advance
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
