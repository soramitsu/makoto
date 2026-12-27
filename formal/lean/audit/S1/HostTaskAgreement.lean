import HostTaskOutcomes
import TaskOutcomes
import TaskWorkerBound

/-! Compare the reachable result set of the two independent runs.
    The projected parent contracts the call of a constant worker.
    The scheduled child runs the closure's Core with explicit budgets. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {obs : Obs} {p : Schema.Program} {a : Input} {fallback : Nat} {test : Nat → Prop}

variable {bs : List UInt8} {b : Raw.Budget} {n : Nat}

def matchesPlan (bs : List UInt8) (obs : Obs) (b : Raw.Budget) (n : Nat) : Bool :=
  (GateRaw.Release.decode bs).any fun p =>
    (TaskProgram.extract p).any fun plan => check p obs b n (· == plan.value)

theorem sameFallback {plan : TaskProgram.Plan} {i : Nat}
    (simple : TaskProgram.extract p = some plan)
    (launch : TaskProgram.launch p = some (i,fallback)) : plan.fallback = fallback := by
  simp only [TaskProgram.extract,launch,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at simple
  obtain ⟨_,_,rfl⟩ := simple
  rfl

variable [DecidableEq (Payload obs)]

theorem agreement (ok : matchesPlan bs obs b n = true) :
    ∃ p i plan, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      TaskProgram.extract p = some plan ∧ TaskProgram.launch p = some (i,plan.fallback) ∧
      TaskProgram.Finishes p (fun v => v = plan.fallback ∨ v = plan.value) 11 ∧
      let D := driver (request i b n) plan.fallback obs
      let S := invariant plan.fallback (· = plan.value) obs
      Correct p D S 0 .start ∧
      Tasks.Bound.finishes (machine p D) (S.result 0) (n+7) (boot obs) ∧
      (∀ z, Tasks.Reachable (machine p D) (boot obs) (.exit (.value z)) ↔
          TaskProgram.Interprets p (.exit z)) ∧
      (∀ z, Tasks.Reachable (machine p D) (granted obs) (.exit (.value z)) → z = plan.value) := by
  obtain ⟨p,dec,ok⟩ := (Option.any_eq_true ..).mp ok
  have canonical : Raw.decodeAll bs = some p := by
    simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using dec
  obtain ⟨plan,simple,checked⟩ := (Option.any_eq_true ..).mp ok
  unfold check at checked
  split at checked <;> try contradiction
  rename_i i fallback launch
  have eq := sameFallback simple launch
  subst fallback
  have ran : valid p (request i b n) obs (· = plan.value) := by
    simpa only [beq_iff_eq] using child (Bool.and_eq_true_iff.mp checked).2
  have correct := total (fallback := plan.fallback) ran
  refine ⟨p,i,plan,Raw.uniqueAt canonical,simple,launch,TaskProgram.checked_termination simple,
    correct.1,correct.2,fun z => (outcomes ran z).trans (TaskProgram.outcomes simple z).symm,?_⟩
  intro z path
  obtain ⟨_,eq,yes⟩ := joined ran path
  cases eq
  exact yes

#print axioms agreement
end Makoto.S1.HostReserve.VC.Scheduled.Fork
