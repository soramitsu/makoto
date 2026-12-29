import HostCellEntryMeter

/-! For every full driver on decoded control, the final tick of a
    successful run is a sharp lower bound. A sufficient allowance
    preserves the whole result including the history of stores. -/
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

variable {S V E : Type} {eng : Engine S V E} {start : S} {out : Answer Raw.Window S V}

theorem paidDrive (ok : drive Raw.machine eng p f b n c start = .success out) :
    c.ticks ≤ out.state.ticks ∧ (c.ticks ≤ b.steps → out.state.ticks ≤ b.steps) ∧
    ∀ u : Raw.Budget, u.depth = b.depth → out.state.ticks ≤ u.steps →
      drive Raw.machine eng p f u n c start = .success out := by
  induction n generalizing c start out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i time
    have room := Bool.eq_false_iff.mpr time
    split at ok <;> try contradiction
    rename_i d effect
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i status result
      have straight := show (Raw.step Raw.machine p b d.advice c).status ≠ .switched by simp [status]
      cases rest : drive Raw.machine eng p f b n (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success last =>
        rw [rest] at ok
        cases ok
        obtain ⟨later,bound,repeatAt⟩ := ih rest
        have le := Nat.le_trans (Sequence.later _) later
        refine ⟨le,fun paid => bound ((metered paid straight).mp room),?_⟩
        intro u depth cover
        have enough := Nat.le_trans later (show last.state.ticks ≤ u.steps from cover)
        have also := (metered (Nat.le_trans le cover) straight).mpr enough
        have same := samePaid (p := p) room also depth d.advice
        simp only [drive,also,Bool.false_eq_true,ite_false,effect,shape,ite_true,same,status,
          result,repeatAt u depth cover]
        rfl
    · rename_i v status result
      split at ok <;> try contradiction
      rename_i done
      cases ok
      have straight := show (Raw.step Raw.machine p b d.advice c).status ≠ .switched by simp [status]
      have le := Sequence.later (p := p) (b := b) (c := c) d.advice
      refine ⟨le,fun paid => (metered paid straight).mp room,?_⟩
      intro u depth cover
      have also := (metered (Nat.le_trans le cover) straight).mpr cover
      have same := samePaid (p := p) room also depth d.advice
      simp only [drive,also,Bool.false_eq_true,ite_false,effect,shape,ite_true,same,status,result,done]

theorem finalTick (ok : drive Raw.machine eng p f b n c start = .success out)
    (init : c.ticks ≤ b.steps) (depth : u.depth = b.depth) (initial : c.ticks ≤ u.steps) :
    if out.state.ticks ≤ u.steps then drive Raw.machine eng p f u n c start = .success out
    else ∃ j ticks, drive Raw.machine eng p f u n c start = .rejected eng.limit j ticks := by
  obtain ⟨_,upper,more⟩ := paidDrive ok
  split
  · exact more u depth (by assumption)
  · rename_i short
    have le := Nat.le_trans (Nat.le_of_not_ge short) (upper init)
    rcases StepBudget.compare (cur := Raw.machine) (p := p) (eng := eng) (f := f)
      (n := n) (c := c) (s := start) le depth with same|cut
    · exact absurd ((paidDrive (same.trans ok)).2.1 initial) short
    · exact cut

#print axioms paidDrive
#print axioms finalTick

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
