import DataFuelPairTable
import DataFuelPairExact

/-! The same Core bytes pass the existing recipe, declaration and
    contract example tests. The resulting host and allocator
    statements use precisely that program and all initial cursors. -/

namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
open Schema
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

attribute [local cbv_eval] parse0 parse1 parse3 parse4 parse7 parse16 parse23
theorem declarations : ArrayExamples.declarations program = true := by cbv

theorem packageAccepted : Package.verify ArrayRecipe.replay core rows = some program := by
  have loaded : decodeAt (core.length+1) core = some program :=
    decodeAll_iff.mpr ⟨256,decoded⟩
  simp [Package.verify,Package.verifyAt,loaded,callsChecked,acyclic,checkedTable,guard]

theorem accepted : PairRows.verify core = some program := by
  have eq : ArrayRecipe.verify core rows = do
      let q ← Package.verify ArrayRecipe.replay core rows
      guard (HostLive.Machine.VC.NoHostBodies q && HostReserve.Bridge.declarations q)
      return q := by
    simp only [ArrayRecipe.verify,Package.verify,Package.verifyAt,decodeAt,packQuickEq,bind_assoc]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  simp [PairRows.verify,eq,packageAccepted,hosts,alloc,declarations,guard]

theorem complete [Meaning] :
    (∀ q, Raw.Represents core q ↔ q = program) ∧ Package.Correct program ∧
      ExampleGoals.Scalar.Verified program ∧
      ∀ next, HostReserve.VC.Package.AllGoals program next ∧
        HostReserve.VC.Package.Correct program next := by
  obtain ⟨unique,models⟩ := PairRows.certified accepted
  exact ⟨unique,(Package.correct packageAccepted).2,models⟩

#print axioms declarations
#print axioms packageAccepted
#print axioms accepted
#print axioms complete
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
