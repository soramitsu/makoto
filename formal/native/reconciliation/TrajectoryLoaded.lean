import RetailTrajectory
import TrajectoryFrame

/-! The concrete execution in a single, writable address space. The
entry state loads the measured pages and data into any surrounding
memory. No later step is told which addresses it may change. -/
namespace NiuePay.Trajectory.Flat
open RetailTrajectory (table sourceRows)
open SailEntry (destination)
open RetailDecode (Memory)
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536
set_option autoImplicit false

def boot (extra : Memory) := layout table extra start

theorem retail :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, t.1.pc = 0x340000000 ∧ ∀ origin extra,
      advance origin 20069979 (boot extra) = some (layout table extra t) ∧
      (∀ a, ¬ reserved a → (layout table extra t).bytes a = (boot extra).bytes a) ∧
      ∀ i : Fin 96, (layout table extra t).bytes (destination+i.val) =
        some (RetailResult.byteAt
          (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) i.val).toNat := by
  obtain ⟨checked,res⟩ := RetailTrajectory.agreement .sail
  obtain ⟨t,ok,eq⟩ := Option.map_eq_some_iff.mp res
  refine ⟨checked,t,congrArg Prod.fst eq,?_⟩
  intro origin extra
  refine ⟨trajectory origin ok extra,frame table extra t start,?_⟩
  intro i
  have oct := RetailTrajectory.byteAgreement .sail i
  rw [ok,Option.map_some,Option.some.injEq] at oct
  rw [← oct]
  simp only [layout,bytes,base,destination]
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rfl

/-- A common state and effect for both decoders, independent of unrelated
memory, including the presence or absence of unobserved addresses. -/
theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ u e, Allowed j e ∧ ∀ origin extra,
      advance origin j (boot extra) = some (layout table extra u) ∧
      effect origin (layout table extra u) = some e ∧
      ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  obtain ⟨t,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  exact confined ok j lt

#print axioms retail
#print axioms everyStep
end NiuePay.Trajectory.Flat
