import HostMixedReplayCover

/-! A single entry task, independent of the type of host observation.
    Include missing transitions as well as reachable faults. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

def Only (r : Pool obs) (q : Node obs) :=
  r.tasks.read 1 = some (.live 10 q) ∧ ∀ j, j ≠ 1 → r.tasks.read j = none

def freshTable (q : Node obs) : Pool obs :=
  ⟨Tasks.Table.empty.push (.live 10 q),Tasks.Table.empty⟩

theorem alone (q : Node obs) : Only (freshTable q) q := by
  refine ⟨rfl,?_⟩
  intro j ne
  simp [freshTable,Tasks.Table.push,Tasks.Table.put,Tasks.Table.empty,ne]

theorem Only.resume (s : Only r q) (v : Node obs) : Only (r.resume 1 10 v) v := by
  refine ⟨rfl,?_⟩
  intro j ne
  simp [Tasks.Pool.resume,Tasks.Table.put,ne,s.2 j ne]

theorem Only.done (s : Only r q) {j tag : Nat} {x : Raw.Full.Value}
    (slot : r.tasks.read j = some (.done tag x)) : False := by
  by_cases h : j = 1
  · subst j
    rw [s.1] at slot
    cases slot
  rw [s.2 j h] at slot
  contradiction

theorem Only.schedule (s : Only r q) :
    Tasks.Step m (.running r) z ↔ Tasks.Fire m r 1 10 (m.dispatch q) z := by
  constructor
  · intro step
    cases step with
    | @schedule _ j tag v _ atSlot ran =>
      by_cases h : j = 1
      · subst j
        rw [s.1] at atSlot
        cases atSlot
        exact ran
      rw [s.2 j h] at atSlot
      contradiction
  exact Tasks.Step.schedule s.1

def Safe (m : Driver obs) (z : PoolState obs) := After m z (JobSafe m)
def Enabled (m : Driver obs) (r : Pool obs) (a : Action obs) : Prop :=
  (∃ z, Tasks.Fire m r 1 10 a z) ∧ ∀ z, Tasks.Fire m r 1 10 a z → Safe m z

theorem Only.enabled (s : Only r q) :
    Safe m (.running r) ↔ Enabled m r (m.dispatch q) := by
  constructor
  · intro safe
    obtain ⟨z,step⟩ := (safe _ .refl).2 r rfl
    exact ⟨⟨z,s.schedule.mp step⟩,fun z hit => later (.step .refl (s.schedule.mpr hit)) safe⟩
  rintro ⟨⟨x,move⟩,keep⟩ z path
  rcases front path with rfl | ⟨u,step,tail⟩
  · exact ⟨by simp,fun _ _ => ⟨x,s.schedule.mpr move⟩⟩
  exact keep u (s.schedule.mp step) z tail

theorem exitSafe {x : Raw.Full.Value} : Safe m (.exit x) := by
  intro z path
  rcases front path with rfl | ⟨_,step,_⟩
  · simp [JobSafe]
  cases step

theorem faultUnsafe {e : Raw.Full.Fault} : ¬ Safe m (.fault e) :=
  fun bad => (bad _ .refl).1 e rfl


#print axioms alone
#print axioms Only.resume
#print axioms Only.done
#print axioms Only.schedule
#print axioms Only.enabled
#print axioms exitSafe
#print axioms faultUnsafe
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
