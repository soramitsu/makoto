import ArenaTrace

/-!
One trace per stopping point. The same slot always has the same
normalized address, even when the allocation serial and size change.
The grouped grants are checked against Core and the argument sizes.
-/
namespace NativeProof.ArenaRecord
open Arena (Event empty run)
open ArenaTrace (Groups action)

def calls : Groups := @calls@

def cleanup : Groups := @cleanup@

theorem lengths :
    calls.length = 35 ∧ calls.flatten.length = 96 ∧
    cleanup.length = 36 ∧ cleanup.flatten.length = 351 := by decide +kernel

theorem signature : ArenaTrace.Signature calls cleanup := by
  unfold ArenaTrace.Signature
  decide +kernel

theorem accepted : ArenaTrace.check empty calls cleanup = true := by decide +kernel

def finalDrops : List Event := [.free ⟨2, 384, 48⟩, .free ⟨28, 6912, 384⟩,
    .free ⟨6, 1920, 48⟩, .free ⟨8, 2688, 48⟩]

theorem last : cleanup[35]? = some finalDrops ∧ ArenaTrace.full calls finalDrops := by
  unfold ArenaTrace.full
  decide +kernel

-- The key released on the refused call and the new key use the
-- very same byte. A release labeled with the old serial fails without
-- consulting the expected schedule. A raw C pointer has no serial.
theorem reuse :
    (calls[6]?.bind (fun es => es[2]?)) = some (.free ⟨9, 3072, 1⟩) ∧
    (calls[7]?.bind (fun es => es[0]?)) = some (.grant ⟨11, 3072, 1⟩) ∧
    (cleanup[8]?.bind (fun es => es[2]?)) = some (.free ⟨11, 3072, 1⟩) ∧
    (run empty ((calls.take 8).flatten ++ [.free ⟨11, 3072, 1⟩])).isSome = true ∧
    run empty ((calls.take 8).flatten ++ [.free ⟨9, 3072, 1⟩]) = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``lengths
  checkNativeProofAxioms ``signature
  checkNativeProofAxioms ``accepted
  checkNativeProofAxioms ``last
  checkNativeProofAxioms ``reuse

end NativeProof.ArenaRecord
