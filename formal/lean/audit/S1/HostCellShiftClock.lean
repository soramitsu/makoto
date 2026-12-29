import HostCellPostCountTrace

/-! Larger initial allowances can make the shift reachable. Use
    the remaining steps and stack depth for its actual execution.
    Keep the same control charge for the callee and its parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


abbrev lift := @Raw.Nesting.lift Raw.Window false
abbrev budget := @Raw.Nesting.budget Raw.Window

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {c z : Config} {s : Calls.State} {out : Calls.Good} {xs : List Raw.Advice}

theorem success (ran : drive Raw.machine Calls.engine p f b n c s = .success out) (up : Config) :
    Raw.run Raw.machine p (budget up b) (lift up c) out.choices =
      (.running,Raw.Nesting.resume up out.state.ticks) := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i d effect
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    · rename_i status result
      cases next : drive Raw.machine Calls.engine p f b n
          (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [next] at ran; contradiction
      | success q =>
        rw [next] at ran
        cases ran
        rw [Raw.run,Raw.Nesting.step]
        simp only [Raw.Nesting.event,status,Raw.continuing,if_true]
        exact ih next
    · rename_i v status result
      split at ran <;> try contradiction
      cases ran
      rw [Raw.run,Raw.Nesting.step]
      simp [Raw.Nesting.event,status,Raw.continuing,Raw.run]

theorem prefixRun (ran : Raw.run Raw.machine p b c xs = (.running,z)) (up : Config) :
    Raw.run Raw.machine p (budget up b) (lift up c) xs = (.running,lift up z) := by
  induction xs generalizing c with
  | nil => cases ran; rfl
  | cons a xs ih =>
    rw [Raw.run] at ran ⊢
    rw [Raw.Nesting.step]
    cases status : (Raw.step Raw.machine p b a c).status <;>
      simp only [Raw.Nesting.event,status,Raw.continuing,Bool.false_eq_true,
        if_true,if_false] at ran ⊢ <;> first | exact ih ran | cases ran

def init (code : Raw.Block) : Config := ⟨Raw.start Raw.machine 6 code,[],0⟩
def fuel (b : Raw.Budget) (code : Raw.Block) := Raw.rank b (init code) + 1

def Limit (p : Schema.Program) (b : Raw.Budget) (up : Config)
    (code : Raw.Block) (result : Calls.Result) : Prop :=
  ∃ before z, Raw.run Raw.machine p (budget up b) (lift up (init code)) before = (.running,z) ∧
    z.ticks = (budget up b).steps ∧ (Raw.step Raw.machine p (budget up b) {} z).status =
      .abort .steps ∧ result = .rejected .limit (place Raw.machine z.live.stack) (b.steps+1)

theorem limit {code : Raw.Block} {result : Calls.Result}
    (stop : PostCount.Cut Raw.machine p b (init code) xs result .limit) (up : Config) :
    Limit p b up code result := by
  obtain ⟨before,rest,z,path,ran,full,reject⟩ := stop
  have used : z.ticks = b.steps := by
    have upper := Raw.runBound (by exact Nat.zero_le _) ran
    have lower : b.steps ≤ z.ticks := by
      unfold spent at full
      split at full <;> try contradiction
      all_goals simp only [Bool.and_eq_true,decide_eq_true_eq] at full <;>
        first | exact full | exact full.2
    exact Nat.le_antisymm upper lower
  have fail := (exhausted (p := p) (a := {}) rfl).mp full
  refine ⟨before,lift up z,prefixRun ran up,?_,?_,?_⟩
  · change up.ticks + z.ticks = up.ticks + b.steps
    rw [used]
  · rw [Raw.Nesting.step]
    simp only [Raw.Nesting.event,fail]
  · rw [used] at reject
    exact reject

#print axioms success
#print axioms prefixRun
#print axioms limit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
