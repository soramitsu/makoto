import ConditionSites

/-! Full retail replay including both extracted flag-test definitions
and arithmetic bodies. The ordering of ordinary projected helper calls
is audited separately from the update of architectural state. -/
namespace NiuePay.Condition
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (State layout boot Allowed reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Effect)
open Body (request action)
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

def effect (o : Origin) (s : State) : Option Effect := do
  let w ← Flat.fetch s.bytes s.pc
  let req ← request o w
  let op ← action s.pc req
  issue o (inflate s.regs) s.bytes s.pc op

def step (o : Origin) (s : State) := (effect o s).map (Flat.commit s)

def advance (o : Origin) : Nat → State → Option State :=
  Nat.rec some (fun _ rest s => (step o s).bind rest)

theorem effectEq (o : Origin) : effect o = Body.effect o := by
  funext s
  simp only [effect,Body.effect,Body.dispatch,issued]

theorem advanceEq (o : Origin) : advance o = Body.advance o := by
  have h : step o = Body.step o := by
    funext s
    rw [step,Body.step,effectEq]
  unfold advance Body.advance
  rw [h]

theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ (u : Machine), ∃ e req a t, Allowed j e ∧ SailMemory.Loads e ∧
      action u.1.pc req = some a ∧ Effects.lookup req = some t ∧
      (∀ env choices, t.observe true env choices = t.observe false env choices ∧
        t.observe false env choices ≠ []) ∧
      ∀ origin extra,
        advance origin j (boot extra) = some (layout table extra u) ∧
        request origin (RetailTrace.word RetailTraceData.pages u.1.pc) = some req ∧
        effect origin (layout table extra u) = some e ∧
        ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  simp only [advanceEq,effectEq]
  exact Effects.everyStep j lt

theorem retail :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, t.1.pc = 0x340000000 ∧ ∀ origin extra,
      advance origin 20069979 (boot extra) = some (layout table extra t) ∧
      (∀ a, ¬ reserved a → (layout table extra t).bytes a = (boot extra).bytes a) ∧
      ∀ i : Fin 96, (layout table extra t).bytes (SailEntry.destination+i.val) =
        some (RetailResult.byteAt
          (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) i.val).toNat := by
  simp only [advanceEq]
  exact Body.retail

#print axioms effectEq
#print axioms advanceEq
#print axioms everyStep
#print axioms retail
end NiuePay.Condition
