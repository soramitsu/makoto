import ResidualArguments
import ResidualStores
import SelectorISAProof

/-!
The input consists of the byte memory, incoming registers and SP.
Read the descriptors and ledger, obtain X8 via the linked packed words
when needed, walk the scalar graph and replay the ledger stores.
Return both observations so that agreement cannot be obtained by
discarding a failed execution or substituting the answer from Core.
-/
namespace NiuePay.A64.Residual.Execution
open NiuePay.Batch Bytes Arguments
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def sample (n : Lengths) (m : Memory) (b : Bases) : Option Word :=
  if n.valid ∧ 1024 ≤ n.kind.toNat then
    Selector.ISA.run Selector.ISA.code (kinds m b)
  else some 0

def run (paths : Adaptive.Paths) (n : Lengths) (s : Totals) (m : Memory) (b : Bases) :
    Option (Outcome Totals) := do
  let x8 ← sample n m b
  Adaptive.walk paths n s (read m b) n.kind.toNat (paths.enter n s x8)

def call (paths : Adaptive.Paths) (m : Memory) (x : Registers) (sp : Word) :
    Option (Outcome Totals × Stores.ResultBytes) := do
  let a ← decode m x sp
  let s ← Stores.readTotals m (x 0)
  let out ← run paths a.lengths s m a.bases
  let result ← Stores.execute a.lengths m (x 0) a.bases
  return (out, result)

variable {m : Memory} {x : Registers} {sp last : Word} {a : Inputs}
    {s : Totals} {data : Data} {n : Lengths} {b : Bases}

-- The sample is a pure expression. It may be computed on a large
-- checked batch too. That path ignores X8 and does not depend on it.
theorem fromBytes (s : Totals) (backed : n.valid → Backing m b n data) :
    run machine n s m b = AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data := by
  have x8 : sample n m b = some (if n.valid ∧ 1024 ≤ n.kind.toNat then
      Selector.measured.value (kinds m b) else 0) := by
    unfold sample
    split
    · exact Selector.ISA.result _
    · rfl
  unfold run
  rw [x8]
  exact batchFromBytes s backed

theorem batch (abi : Convention m x sp last a)
    (layout : Stores.Layout m (x 0) sp s a.bases a.lengths data) :
    ∃ result : Stores.ResultBytes,
      call machine m x sp = some (result.out, result) ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) a.lengths s data =
        some result.out ∧
      BatchPost a.lengths s (AdaptiveBatch.rows data 0 a.lengths.kind.toNat) result.out ∧
      Stores.Published m (x 0) sp a.bases a.lengths data result ∧
      decode result.after x sp = some a := by
  obtain ⟨result, writes, core, post, published⟩ := Stores.batch layout
  refine ⟨result, ?_, core, post, published,
    arguments (Arguments.stable abi published.other published.stack)⟩
  unfold call
  rw [arguments abi, Stores.readback layout.opening]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [fromBytes s layout.backed, core, writes]
  rfl

#print axioms fromBytes
#print axioms batch
end NiuePay.A64.Residual.Execution
