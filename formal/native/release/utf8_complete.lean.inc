import Utf8WalkSource
import Utf8Scan
import Utf8Dispatch
namespace Norito.Release.Utf8Complete
open Norito.Release.Utf8Dispatch MakotoPkg.m_simdutf8
noncomputable section
open Classical

theorem sourceLanguage (xs : List (BitVec 8)) : SourceLanguage xs := by
  intro p e lo hi
  exact Utf8WalkSource.walk xs (fun p e lo hi => Utf8Scan.fromSource xs p e ⟨lo,hi⟩) p e ⟨lo,hi⟩

/-- Bytes named by the incoming immutable slice descriptor. -/
def memory (heap : Nat → BitVec 8) (base : BitVec 64) (cap : BitVec 64) : List (BitVec 8) :=
  List.ofFn fun i : Fin cap.toNat => heap (base.toNat+i.val)

theorem readAt (heap : Nat → BitVec 8) (base cap : BitVec 64) (i : Nat) (inside : i<cap.toNat) :
    Utf8Pack.read (memory heap base cap) i = heap (base.toNat+i) := by
  simp [Utf8Pack.read,memory,List.getD_eq_getElem?_getD,inside]

def w0 (b : Bool) : BitVec 32 := if b then 1 else 0

theorem returned {heap : Nat → BitVec 8} {base cap p e : BitVec 64} {v : Bool}
    (run : Run (memory heap base cap) p.toNat e.toNat v) :
    w0 v = (if sf_accepts (Utf8Pack.source (memory heap base cap)) p.toNat e.toNat then 1 else 0) :=
  register p e run (sourceLanguage _)

/-- Every incoming span has a return, and all admissible executions give the same W0. -/
theorem validator (heap : Nat → BitVec 8) (base cap p e : BitVec 64)
    (addressable : base.toNat+cap.toNat ≤ 2^64) :
    (∀ i < cap.toNat, base.toNat+i < 2^64 ∧
      Utf8Pack.read (memory heap base cap) i = heap (base.toNat+i)) ∧
    ∃ v, Run (memory heap base cap) p.toNat e.toNat v ∧
      (∀ u, Run (memory heap base cap) p.toNat e.toNat u → u=v) ∧
      w0 v = (if sf_accepts (Utf8Pack.source (memory heap base cap)) p.toNat e.toNat then 1 else 0) := by
  obtain ⟨v,run⟩ := total (memory heap base cap) p.toNat e.toNat
  refine ⟨fun i inside => ⟨by omega,readAt _ _ _ _ inside⟩,v,run,?_,returned run⟩
  intro u other
  have eq := (returned other).trans (returned run).symm
  cases u <;> cases v <;> simp_all [w0]
end
end Norito.Release.Utf8Complete

#print axioms Norito.Release.Utf8Complete.validator
open Lean in
run_cmd do
  let mut allowed := #[`propext,`Classical.choice,`Quot.sound]
  for dep in #[`Norito.Release.Utf8Pack.full,`Norito.Release.Utf8BlockSource.packedLanes] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for ax in ← collectAxioms `Norito.Release.Utf8Complete.validator do
    unless allowed.contains ax do throwError "unexpected UTF-8 validator dependency {ax}"
