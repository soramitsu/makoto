import TaskFairChoice

/-! Every finite prefix of a continuing scheduler admits an infinite
    continuation that serves each continuously enabled task. -/
namespace Makoto.S1.Tasks.Fair
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {initial : State Q V F} {r t : Pool Q V} {i j n : Nat}

structure Schedule (m : Machine Q V F) (r : Pool Q V)
    (states : Nat → Pool Q V) (pick : Nat → Nat) : Prop where
  first : states 0 = r
  move : ∀ n, Moves m (states n) (pick n) (states (n+1))

def WeaklyFair (m : Machine Q V F) (states : Nat → Pool Q V) (pick : Nat → Nat) :=
  ∀ i start, (∀ n, start ≤ n → Enabled m (states n) i) → ∃ n, start ≤ n ∧ pick n = i

theorem Schedule.reached {states : Nat → Pool Q V} {pick : Nat → Nat}
    (h : Schedule m r states pick) (path : Reachable m initial (.running r)) (n : Nat) :
    Reachable m initial (.running (states n)) := by
  induction n with
  | zero => rw [h.first]; exact path
  | succ n ih => exact .step ih (h.move n).step

theorem Continues.schedule (h : Continues m initial) (path : Reachable m initial (.running r)) :
    ∃ states pick, Schedule m r states pick ∧ WeaklyFair m states pick := by
  let Here := {t : Pool Q V // Reachable m initial (.running t)}
  have options (x : Here) (n : Nat) :
      ∃ y : Nat × Here, Moves m x.val y.1 y.2.val ∧
        (Enabled m x.val (ticket n).1 → y.1 = (ticket n).1) := by
    obtain ⟨i,t,move,preferred⟩ := h.choose x.property (ticket n).1
    exact ⟨⟨i,⟨t,.step x.property move.step⟩⟩,move,preferred⟩
  let chosen (x : Here) (n : Nat) := Classical.choose (options x n)
  let run : Nat → Here := Nat.rec ⟨r,path⟩ fun n x => (chosen x n).2
  let states (n : Nat) := (run n).val
  let pick (n : Nat) := (chosen (run n) n).1
  refine ⟨states,pick,⟨rfl,fun n => (Classical.choose_spec (options (run n) n)).1⟩,?_⟩
  intro i start enabled
  obtain ⟨n,late,slot⟩ := turns start i
  have atSlot : Enabled m (states n) (ticket n).1 := slot.symm ▸ enabled n late
  exact ⟨n,late,((Classical.choose_spec (options (run n) n)).2 atSlot).trans slot⟩

#print axioms Schedule.reached
#print axioms Continues.schedule
end Makoto.S1.Tasks.Fair
