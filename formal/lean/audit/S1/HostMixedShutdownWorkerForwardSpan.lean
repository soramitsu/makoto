import HostMixedShutdownWorkerForwardReset

/-! Advance control over the six count and reset writes. Preserve
    both the remaining outer loop and its pending return cursor. -/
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


open EchoStart (cursor)

theorem extraField {i j : Nat} {k : StmtKind}
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (lt : i < 11)
    (hit : ((EchoHandoff.path sp).map (fun x => (x.1,x.2.1)))[i]? = some (j,k)) :
    ∃ a, body.loop.body[4+i]? = some ⟨k,j,a⟩ := by
  rw [← point.code,List.getElem?_map,List.getElem?_take_of_lt lt] at hit
  obtain ⟨⟨kind,site,a⟩,idx,ok⟩ := Option.map_eq_some_iff.mp hit
  cases ok
  rw [← List.getElem?_drop]
  exact ⟨a,idx⟩

theorem Layout.advance (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (eff : Passing p g sp w x y) (done : Counted p g w x y) (reset : Reset p g w x (got w x y))
    (room : 22 ≤ b.steps) :
    Segment p g b 6 (cursor w.ctrl.saved 16 (body.inside 9))
      (middle w x (flag w x y)) (cursor w.ctrl.saved 22 (body.inside 15))
      (after w x (EchoHandoff.initial (got w x y))) := by
  obtain ⟨_,q0⟩ := extraField (j := 16) (k := .Let 14 (.Cast (.Copy 12) .Usize false))
    point (by decide : 5 < 11) rfl
  obtain ⟨_,q1⟩ := extraField (j := 17) (k := .Let 15 EchoReceive.total)
    point (by decide : 6 < 11) rfl
  obtain ⟨_,q2⟩ := extraField (j := 18) (k := .Assign ⟨5,[]⟩ (.Copy 15))
    point (by decide : 7 < 11) rfl
  obtain ⟨_,q3⟩ := extraField (j := 19) (k := .Let 16 (.Cast (.Copy 12) .U64 false))
    point (by decide : 8 < 11) rfl
  obtain ⟨_,q4⟩ := extraField (j := 20) (k := .Let 17 (EchoStart.zero .U64))
    point (by decide : 9 < 11) rfl
  obtain ⟨_,q5⟩ := extraField (j := 21) (k := .Let 18 EchoHandoff.stopped)
    point (by decide : 10 < 11) rfl
  let line := fun i => cursor w.ctrl.saved (16+i) (body.inside (9+i))
  have a : Segment p g b 1 (line 0) (middle w x (flag w x y))
      (line 1) (middle w x (amount w x y)) :=
    flat q0 (by decide) (by omega) (h.during eff.typedFlag _ _) done.cast rfl
  have d : Segment p g b 1 (line 1) (middle w x (amount w x y))
      (line 2) (middle w x (sum w x y)) :=
    flat q1 (by decide) (by omega) (h.during done.typedAmount _ _) done.add rfl
  have e : Segment p g b 1 (line 2) (middle w x (sum w x y))
      (line 3) (middle w x (filled w x y)) :=
    flat q2 (by decide) (by omega) (h.during done.typedSum _ _) done.assign rfl
  have last : Segment p g b 1 (line 3) (middle w x (filled w x y))
      (line 4) (middle w x (got w x y)) :=
    flat q3 (by decide) (by omega) (h.during done.typedFill _ _) done.last rfl
  have acc : Segment p g b 1 (line 4) (middle w x (got w x y))
      (line 5) (middle w x (resetAt (got w x y))) :=
    flat q4 (by decide) (by omega) (h.during done.typedGot _ _) reset.acc rfl
  have stop : Segment p g b 1 (line 5) (middle w x (resetAt (got w x y)))
      (line 6) (after w x (EchoHandoff.initial (got w x y))) :=
    flat q5 (by decide) (by omega) (h.during reset.typedAcc _ _) reset.stop rfl
  exact a.chain (d.chain (e.chain (last.chain (acc.chain stop))))

#print axioms extraField
#print axioms Layout.advance
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
