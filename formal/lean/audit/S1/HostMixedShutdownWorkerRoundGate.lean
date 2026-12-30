import HostMixedShutdownWorkerRoundTime

/-! Replay the outer guard in the received store, including the
    final false test at the round cap. -/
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


def branch (body : EchoStart.Body) (n : Nat) :=
  if n < 1000000 then body.inside 0 else body.outside

theorem State.guarded (s : State p g x y t bs index n) (point : EchoStart.Worker p g body sp) :
    State p g x y (EchoStart.guarded t n) bs index n := by
  refine ⟨⟨EchoStart.preserve s.round.toInputsOK (by decide) (by decide) (EchoReceive.bitFree _),
    (putOther (by decide : 7 ≠ 6)).trans s.round.rounds,s.round.bound⟩,
    s.reserved.write (i := 7) (by decide) _,?_⟩
  exact localWrite (v := bit (decide (n < 1000000))) s.fit point.condition
    (Static.hasFits (by rfl) .bit)

theorem gate (h : Layout p g body sp b x y w)
    (s : State p g x y t bs index n) (room : tick+54 ≤ b.steps) :
    Segment p g b 4 (Exit.nextRound w x body t tick).ctrl (after w x t)
      (cursor w.ctrl.saved (tick+27) (branch body n)) (after w x (EchoStart.guarded t n)) := by
  let tail := Raw.Cont.loop body.loop.raw .head false :: body.outside
  let test := cursor w.ctrl.saved (tick+26) (.block ⟨body.loop.head,0⟩ :: tail)
  let endAt := cursor w.ctrl.saved (tick+27) (.block ⟨body.loop.head,1⟩ :: tail)
  let used := cursor w.ctrl.saved (tick+27) tail
  let start := after w x t
  let next := after w x (EchoStart.guarded t n)
  obtain ⟨check,jump,_⟩ := EchoStart.head (w := start.world) (rs := start.tape) h.who s.round
  have valid := s.guarded h.point
  have a : Segment p g b 1 (cursor w.ctrl.saved (tick+25) (body.top false)) start test start := by
    apply step (a := {}) (h.during s.fit _ _) (by change tick+25 < b.steps;omega)
      (by change 3 < (47 : Nat);decide) rfl
    simp only [Raw.step,Raw.dispatch,EchoStart.Body.top,cursor,Raw.phaseStep,
      Nat.not_lt_of_ge (by omega : tick+25+1 ≤ b.steps),ite_false]
    exact ⟨rfl,rfl⟩
  have d : Segment p g b 1 test start endAt next :=
    flat (pc := 4) (k := .Let 7 EchoStart.check) (sp := body.loop.headSpan) rfl (by decide)
      (by omega) (h.during s.fit _ _) check rfl
  have e : Segment p g b 1 endAt next used next :=
    step (a := {}) (h.during valid.fit _ _) (by change tick+27 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  have last : Segment p g b 1 used next
      (cursor w.ctrl.saved (tick+27) (branch body n)) next := by
    refine step (c := used) (u := next) (a := {condition := decide (n < 1000000)}) (h.during valid.fit _ _)
      (by change tick+27 < b.steps;omega) (by change 3 < (47 : Nat);decide) jump ?_
    by_cases more : n < 1000000
    · rw [decide_eq_true more,branch,if_pos more]
      exact ⟨rfl,rfl⟩
    rw [decide_eq_false more,branch,if_neg more]
    exact ⟨rfl,rfl⟩
  exact a.chain (d.chain (e.chain last))

#print axioms State.guarded
#print axioms gate
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
