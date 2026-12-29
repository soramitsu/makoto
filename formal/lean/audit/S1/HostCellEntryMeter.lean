import HostCellEntryThresholds

/-! For an ordinary step that continues or returns, the clock guard
    accepts exactly the allowances covering its next clock reading.
    This includes zero-cost control transitions after the last tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

variable {adv : Raw.Advice}

theorem metered (started : c.ticks ≤ u.steps)
    (ok : (Raw.step Raw.machine p b adv c).status ≠ .switched) :
    spent Raw.machine u c = false ↔ (Raw.step Raw.machine p b adv c).state.ticks ≤ u.steps := by
  unfold Raw.step at ok ⊢
  unfold spent
  cases top : c.live.stack with
  | nil => exact iff_of_true rfl started
  | cons fr tail =>
    cases fr with
    | block w =>
      rw [top,Raw.dispatch] at ok
      simp only [Raw.dispatch]
      cases read : Raw.machine.fetch w with
      | none => exact iff_of_true rfl started
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [read,Raw.fetch] at ok
        rw [Raw.fetch]
        split at ok
        · exact absurd rfl ok
        · rename_i no
          rw [if_neg no]
          simp only [Option.isSome_some,Bool.true_and,decide_eq_false_iff_not,Nat.not_le]
          split
          · exact Iff.rfl
          · rw [(Raw.actionCost ..).2]
            exact Iff.rfl
    | loop l ph first =>
      cases ph <;> simp only [Raw.dispatch,Raw.phaseStep] <;> (repeat' split) <;>
        simp [Nat.lt_iff_add_one_le,Raw.stop,Raw.moving,Raw.Config.set,started]

theorem samePaid (room : spent Raw.machine b c = false)
    (also : spent Raw.machine u c = false) (depth : u.depth = b.depth) (adv : Raw.Advice) :
    Raw.step Raw.machine p u adv c = Raw.step Raw.machine p b adv c := by
  rcases Nat.le_total u.steps b.steps with le|le
  · exact StepBudget.same le depth also
  · exact (StepBudget.same le depth.symm room).symm

#print axioms metered
#print axioms samePaid

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
