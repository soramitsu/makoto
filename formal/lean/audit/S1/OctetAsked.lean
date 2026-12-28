import OctetResult
import OctetItems

namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

/-- Generate the actual two questions, including every hypothesis. -/
theorem asked : ∃ gs, goals program boundary = some gs ∧
    gs.map (question (·+3) (fun _ => true) 32) = items.map fun x => some x.question := by
  obtain ⟨gs,made⟩ : ∃ gs, goals program boundary = some gs := Option.isSome_iff_exists.mp (by cbv)
  refine ⟨gs,made,?_⟩
  cbv at made
  cases made
  evaluate

#print axioms asked
end Makoto.S1.Raw.Full.Goal.Cert.Octet
