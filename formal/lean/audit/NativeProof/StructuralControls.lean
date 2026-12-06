import audit.NativeProof.StructuralCache

namespace NativeProof.StructuralIntern
open ScalarNodes ScalarConstruction

private def first : Arena (List Int) := (insert (empty _) (.atom [0,1])).1
private def second : Arena (List Int) := (insert first (.atom [1,0])).1

theorem hit_id : (insert second (.atom [1,0])).2 = 1 := by decide
theorem fresh_id : (insert first (.atom [1,0])).2 = 1 := by decide
theorem appended_key : second.nodes[1]? = some (.atom [1,0]) := by decide
theorem stored_id : lookup (.atom [1,0]) second.entries = some 1 := by decide

end NativeProof.StructuralIntern
