import Utf8Complete
namespace Norito.Release.Utf8WordsResult
open MakotoPkg.m_simdutf8 Norito.Release.Utf8Complete Norito.Release.Utf8Dispatch
open Norito.Release.Utf8Pack (source len)
noncomputable section
open Classical

/-- On the signed borrowed-range precondition, the private entry's relocated
  scalar/vector path returns the signed eight-byte scanner with zero history. -/
theorem returned (heap : Nat → BitVec 8) (base cap p e : BitVec 64) (fit : p.toNat≤e.toNat ∧ e.toNat≤cap.toNat)
    (addressable : base.toNat+cap.toNat ≤ 2^64) :
    ∃ v, Run (memory heap base cap) p.toNat e.toNat v ∧
      (∀ u, Run (memory heap base cap) p.toNat e.toNat u → u=v) ∧
      w0 v = (if sf_scan (source (memory heap base cap)) p.toNat e.toNat 0 then 1 else 0) := by
  let xs := memory heap base cap
  have length : xs.length=cap.toNat := by simp [xs,memory]
  obtain ⟨_,v,run,unique,result⟩ := validator heap base cap p e addressable
  refine ⟨v,run,unique,?_⟩
  have enough : e.toNat≤xs.length := length ▸ fit.2
  have accepted : sf_accepts (source xs) p.toNat e.toNat ↔ sf_scan (source xs) p.toNat e.toNat 0 := by
    rw [Utf8Scan.fromSource xs _ _ ⟨fit.1,enough⟩]
    simp only [sf_accepts,len,sourceLanguage xs p.toNat e.toNat fit.1 enough]
    simp [fit.1,enough]
  change w0 v = (if sf_accepts (source xs) p.toNat e.toNat then 1 else 0) at result
  rwa [propext accepted] at result

end
end Norito.Release.Utf8WordsResult

#print axioms Norito.Release.Utf8WordsResult.returned
open Lean in
run_cmd do
  let allowed := ← collectAxioms `Norito.Release.Utf8Complete.validator
  for ax in ← collectAxioms `Norito.Release.Utf8WordsResult.returned do
    unless allowed.contains ax do throwError "unexpected UTF-8 word scanner dependency {ax}"
