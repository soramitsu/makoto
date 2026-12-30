import DataCompoundDirect

/-! The same Core and the same ordered questions as the direct proof
    route. The caller supplies the base and goal digests for this file check. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}
variable {proof : SourceProof.Proofs}

def files (bs : List UInt8) (level : Nat → Nat) (cert : Resolution) (fuel n : Nat)
    (proof : SourceProof.Proofs) : Option (Program × Rows) := do
  let (p,rows) ← inspect bs level cert fuel
  guard (SourceProof.declarations p proof.base proof.lemmas)
  guard (Receipts.complete proof.base p proof.functions (SourceProof.regular rows))
  guard (discharged p n (infer p rows) rows)
  return (p,rows)

theorem sameFiles {dep : Nat → Nat} :
    files bs level (.layers dep) fuel n proof =
    verifyInferredFiles bs level dep fuel n proof := rfl

theorem verifiedFiles (ok : files bs level cert fuel n proof = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ FileOrder p rows proof ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [files,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,decl,_,regular,_,calls,rfl,rfl⟩ := ok
  obtain ⟨read,goals,correct⟩ := caller made (fun _ => SourceProof.declared decl)
    (fun _ => Evidence.valid (Receipts.covered regular)) calls
  refine ⟨read,ordered decl regular,fun m => ?_,goals,correct⟩
  letI := m
  have lemmas := SourceProof.declared decl
  exact ⟨lemmas,discharge lemmas calls (Evidence.valid (Receipts.covered regular))⟩

theorem sameRows {out : Rows} {q : Program} {other : Resolution}
    (left : verify bs level cert fuel n = some (p,rows))
    (right : files bs level other fuel n proof = some (q,out)) : p = q ∧ rows = out := by
  simp only [verify,files,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at left right
  obtain ⟨⟨_,_⟩,run,_,_,_,_,_,_,rfl,rfl⟩ := left
  obtain ⟨⟨_,_⟩,made,_,_,_,_,_,_,rfl,rfl⟩ := right
  exact determined run made

#print axioms sameFiles
#print axioms verifiedFiles
#print axioms sameRows
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
