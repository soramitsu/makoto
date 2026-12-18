import AdaptiveBatchRows
import AdaptiveSelectorRelease
import ResidualEntryProof
import ResidualRegularAgreement
import ResidualCheckedAgreement
import ResidualAgreement

/-!
The kernel checks the four projected cuts here, then the induction and
the released Core theorem. The common input is a family of stable typed
columns. The machine projection, instruction semantics, external ABI,
address separation and memory correspondence are outside this theorem.
-/
namespace NiuePay.A64.Residual
open NiuePay.Batch
set_option autoImplicit false

def machine : Adaptive.Paths where
  enter := entry
  row
    | .regular => Regular.regular
    | .mixed => run
    | .checked => Checked.checked

theorem equations : Adaptive.Equations machine where
  entry := entryEq
  regular := fun n s d i r _ => Regular.regularEq n s d i r
  mixedRow := fun n s d i r _ => mixedRow n s d i r
  checked := fun n s d i r _ => Checked.checkedEq n s d i r

def count (data : AdaptiveBatch.Columns) : Word :=
  Selector.measured.value (fun j => (data j).k)

/-- The initial projection receives the measured count. It only uses
that count on the large, fast path. Validity of the actual reads then
follows from the length threshold, independently of how many rows pass. -/
theorem selection (n : Lengths) (data : AdaptiveBatch.Columns) (shape : n.flags = n.kind) :
    Selector.execute Selector.released n.kind (fun j => (data j).k) =
        some (Adaptive.mixed n (count data)) ∧
    (1024 ≤ n.flags.toNat → ∀ j : Nat, j < 257 → j < n.kind.toNat) := by
  have h := Selector.measuredResult n.kind n.flags (fun j => (data j).k) shape
  rw [Selector.same, shape] at h
  rw [shape]
  exact h

def execute (n : Lengths) (s : Totals) (data : AdaptiveBatch.Columns) :=
  Adaptive.walk machine n s (fun j => some (data j)) n.kind.toNat
    (machine.enter n s (count data))

theorem agreement (n : Lengths) (s : Totals) (data : AdaptiveBatch.Columns) :
    execute n s data =
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data := by
  have perm : Selector.measured.indices.Perm (List.range 256) :=
    Selector.complete ▸ (Selector.sort_perm Selector.measured.indices).symm
  have result := (AdaptiveBatch.paths (AdaptiveBatch.allRows .residual)
    equations n s data _ perm).2
  have sum : Selector.sample (fun j => (data j).k) Selector.measured.indices = count data := by
    simp only [Selector.sample, Selector.flatten]
    change (0#64) + count data = count data
    exact BitVec.zero_add _
  rw [sum] at result
  exact result

/-- Total agreement includes shape refusal, exact prefix, first error,
counter and amount overflows, and unchanged totals on empty input. -/
theorem batch (n : Lengths) (s : Totals) (data : AdaptiveBatch.Columns) :
    ∃ out, execute n s data = some out ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data = some out ∧
      BatchPost n s (AdaptiveBatch.rows data 0 n.kind.toNat) out ∧
      (roomLoop step n s (AdaptiveBatch.rows data 0 n.kind.toNat)).returns .entry out := by
  obtain ⟨out, result, post⟩ := AdaptiveBatch.releasedBatch .residual n s data
  exact ⟨out, (agreement n s data).trans result, result, post⟩

theorem chunks (sample : Adaptive.Sample) (s : Totals) (k : Nat) (parts : List (List Row))
    (small : ∀ xs ∈ parts, xs.length ≤ 65535) :
    Adaptive.drive machine sample s k parts = some (DeltaStream.observe s k parts.flatten) :=
  Adaptive.chunks equations sample s k parts small

theorem retry {xs : List Row} {s : Totals} {out : Outcome Totals}
    (a b : Word) (small : xs.length ≤ 65535)
    (actual : Adaptive.call machine (DeltaStream.shape xs.length) s xs a = some out)
    (bad : out.code ≠ 0) :
    let rest := xs.drop out.accepted.toNat
    Adaptive.call machine (DeltaStream.shape rest.length) out.totals rest b =
      some ⟨out.totals, 0, out.code⟩ :=
  Adaptive.retry equations a b small actual bad

#print axioms equations
#print axioms selection
#print axioms agreement
#print axioms batch
#print axioms chunks
#print axioms retry
end NiuePay.A64.Residual
