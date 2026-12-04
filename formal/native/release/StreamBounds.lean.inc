import FixedRounds
import ShaLoopModel

/-! Compose a bounded caller byte phase with the selected compression callee.
A call charges the BL and every callee instruction including RET. -/
namespace Norito.Native.StreamBounds
open Norito.Native.ShaStream
open Norito.Native.FixedRounds (Concrete)

/-- Every execution in this bounded tree stops at the end of the byte phase.
Callee data effects may be chosen anew at every call. -/
inductive Finishes (ops : List Op) (callIdx : Nat) (body : Array FixedRounds.Op) :
    Nat → State → Prop
  | done {s fuel} (h : s.pc = ops.length) : Finishes ops callIdx body fuel s
  | localStep {s fuel} (ordinary : s.pc ≠ callIdx) (available : 1 ≤ fuel)
      (cont : ∀ choice, Finishes ops callIdx body (fuel-1) (step ops choice s)) :
      Finishes ops callIdx body fuel s
  | call {s fuel cost} (atCall : s.pc = callIdx) (available : cost+1 ≤ fuel)
      (ret : ∀ (input : Concrete) oracle, FixedRounds.returns body oracle cost 0 input = true)
      (cont : ∀ choice, Finishes ops callIdx body (fuel-(cost+1)) (step ops choice s)) :
      Finishes ops callIdx body fuel s

theorem compose (body : Array FixedRounds.Op) (cost callIdx : Nat) (ops : List Op)
    (ret : ∀ (input : Concrete) oracle, FixedRounds.returns body oracle cost 0 input = true)
    {s k fuel} (caller : ExitWithin ops k s) (budget : k*(cost+1) ≤ fuel) :
    Finishes ops callIdx body fuel s := by
  induction k generalizing fuel s with
  | zero => exact .done caller
  | succ k ih =>
    rcases caller with done_ | more
    · exact .done done_
    · rw [Nat.succ_mul] at budget
      by_cases callAt : s.pc = callIdx
      · apply Finishes.call callAt (cost := cost) (by omega) ret
        intro choice
        exact ih (more choice) (by omega)
      · apply Finishes.localStep callAt (by omega)
        intro choice
        exact ih (more choice) (by omega)

end Norito.Native.StreamBounds
