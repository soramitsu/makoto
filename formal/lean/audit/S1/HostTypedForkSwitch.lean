import HostTypedForkAcross
import HostTypedRejoinSelect
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

def yesArm : Network.Answer Raw.Full.Value := encode unit {}

def enterArm (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (q : Raw.Config C) :=
  (Raw.step cur p b {} q).state

theorem arm (ok : Rejoin.select cur p cfg s tr id = some h)
    (room : cfg.ticks + 1 ≤ b.steps) :
    (Raw.step cur p b {} cfg).status = .running ∧
    ∃ yes next tail, (enterArm cur p b cfg).live.stack =
      .block (cur.start yes) :: .block next :: tail ∧ (enterArm cur p b cfg).ticks = cfg.ticks+1 ∧
      ∃ c site span no, cfg.live.stack = .block c :: tail ∧
        cur.fetch c = some (⟨.Switch (.Move tr.dst) [⟨.Bind 1 [some h.slot],yes⟩,⟨.None,no⟩],site,span⟩,next) := by
  obtain ⟨c,tail,next,site,span,yes,no,stack,hit⟩ := (Rejoin.selected ok).fetch
  have step : (Raw.step cur p b {} cfg).status = .running ∧
      (enterArm cur p b cfg).live.stack = .block (cur.start yes) :: .block next :: tail ∧
      (enterArm cur p b cfg).ticks = cfg.ticks + 1 := by
    simp [enterArm,Raw.step,Raw.dispatch,stack,Raw.fetch,hit,Raw.locking,Raw.plan,Raw.act,
      Raw.moving,Raw.Config.set,Nat.not_lt.mpr room]
  exact ⟨step.1,yes,next,tail,step.2.1,step.2.2,c,site,span,no,stack,hit⟩

theorem selectedStep (ok : Rejoin.select cur p cfg s tr id = some h) (atQ : Here x cfg)
    (room : cfg.ticks + 1 ≤ b.steps) (code : Codes Raw.Full.Value) :
    LocalStep cur p b x yesArm ∧ Here (tick cur p b code x yesArm) (enterArm cur p b cfg) := by
  have step := (arm ok room).1
  have ordinary := (Rejoin.selected ok).command
  have run := activeRun code x.pool x.stack unit atQ.1 ordinary (a := {}) rfl rfl step
  rw [current atQ] at run
  refine ⟨⟨cfg,atQ.2.1,ordinary,?_⟩,?_⟩
  · unfold event
    rw [ordinary,atQ.2.2]
    change (Raw.step cur p b {({} : Raw.Advice) with moreTasks := !(liveOthers x.pool).isEmpty}
      cfg).status = .running
    rw [ordinaryStep ordinary]
    exact step
  · unfold yesArm
    rw [run]
    exact there atQ.1

#print axioms arm
#print axioms selectedStep
end Makoto.S1.Cooperative.Network.Typed.Fork
