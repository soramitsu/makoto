import LocalCDirectEnter

/-!
Successful first command, from the table constructor up to lookup_end.
No Eval, descriptor, slot, chain, candidate list, clock, or intermediate
input file is an assumption of this theorem.
-/
namespace NativeProof.LocalCEnter
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Files Policy matchesFiles)
open LocalCEntry (x)
open LocalCGuardLog (Difference)
open LocalCPrepare (Initial Command Valid start clock Answer constructed emptyAnswer)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m : Memory} {f g : Files}
  {order : List (Fin 4)} {delta : Difference} {c : Command}

def First (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (c : Command) (delta : Difference) :=
  Checked v p m f g (plain v (start v order c) o)
    (observed v (start v order c) o (clock c.key c.val) delta)
    (fun t => Answer v t c.key 0 c.insert c.insert)

theorem first (p : Policy) (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (perm : order.Perm [0,1,2,3]) (good : Valid c) :
    First v p m f g order o c delta := by
  obtain ⟨s,u,run,zero,inputs⟩ := constructed p init perm good
  obtain ⟨entry,tail,slot,info⟩ := inputs.empty zero
  have room : LocalCLookup.Room u x c.insert := by
    intro _ _ _
    rw [info]
    decide
  apply joined o io fresh different run inputs entry tail room
  intro j t done state
  have bound := done.bounds.2
  rw [info] at bound
  have pos : j = 0 := Nat.eq_zero_of_le_zero bound
  subst j
  exact emptyAnswer slot info good.flag state

run_cmd do
  checkNativeProofAxioms ``first

end NativeProof.LocalCEnter
