import LinkedExecution
import ResidualDriverViews

namespace NiuePay.A64.Residual.Fetch
open NiuePay.Batch Bytes Driver
open AdaptiveBatch (rows)
set_option autoImplicit false
set_option maxHeartbeats 5000000

def invoke (p : Program) : Chain.Invoke := fun m x sp =>
  (call p m x sp).map fun result => (result.out, result.after)

theorem same (p : Program) : invoke p = Publication.invoke := by
  funext m x sp
  unfold invoke Publication.invoke
  rw [callEq]

-- Start with one set of source columns and the 16 caller-supplied views.
-- Each backedge now invokes the handlers constrained by the linked image.
theorem million (p : Program) {base : Word} {b : Bases} {data : Data}
    {s : Totals} {m : Memory} {supply : Supply}
    (initial : Stores.RecordAt m base s)
    (prepared : ∀ i, i < 16 → Prepared base 1000000 b data (blockStart i) (blockEnd i)
      (supply (blockStart i) (blockEnd i))) :
    let r := reference s data 1000000
    ∃ e after,
      drive (invoke p) .timed (window supply data) base 65535 1000000 16 0 m = some (e, after) ∧
      Matches .timed 65535 1000000 r e ∧ Stores.RecordAt after base r.totals ∧
      Exact step s (rows data 0 1000000) ⟨r.totals, e.index, e.code.toNat⟩ ∧
      (e.passed = true ↔ r.code = 0) ∧ (e.passed = true → e.index = 1000000) := by
  rw [same]
  obtain ⟨e, after, ⟨ran, matchesRef, ledger⟩, exactRows, ok, count⟩ := fromColumns initial prepared
  exact ⟨e, after, ran, matchesRef, ledger, exactRows, ok, count⟩

#print axioms same
#print axioms million
end NiuePay.A64.Residual.Fetch
