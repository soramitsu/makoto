import audit.NativeProof.TranslateRoots
import audit.NativeProof.MatrixDriver

namespace NativeProof.TranslateRoots
open CoreExec MatrixWire

/-- Each successful invocation of the four fixed Makoto Core functions
refutes its actual emitted branch, for every integer vector of the right
width. This supplies the final argument of translated_claim directly. -/
theorem matrix_refutes (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id = some (Matrix.compiled aid pid gid))
    (adder : p aid = some Addition.compiled) (product : p pid = some (Product.compiled aid))
    (cmp : p gid = some Comparison.compiled) (xs : List Int) (out : Branches)
    (accepted : ∀ b ∈ out, ∃ (m : Input) (ws : List Nat) (fuel : Nat),
      columns m = xs.length + 1 ∧
      multipliers m = (MatrixTransport.picked (ws.zip b)).map Prod.fst ∧
      cells m = MatrixTransport.flatten (columns m) (MatrixTransport.picked (ws.zip b)) ∧
      observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none =
        some (.flag true,none)) : Refutes xs out := by
  intro b mem holds
  obtain ⟨m,ws,fuel,width,weights,inputs,accepted⟩ := accepted b mem
  apply MatrixDriver.signed p id aid pid gid entry adder product cmp m (ws.zip b)
    weights inputs xs width.symm fuel accepted
  intro r inZip
  exact holds _ (List.of_mem_zip inZip).2

end NativeProof.TranslateRoots
