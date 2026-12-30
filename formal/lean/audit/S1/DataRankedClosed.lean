import DataRankedCompletion

/-! Verify that the known and ranked functions together need no
    answers from the rest. Derive uniqueness only on that union. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Foundation
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def closed (p : Program) (known pending : Nat → Bool) (u : Plan) : Bool :=
  check p known pending u &&
    p.specFns.zipIdx.all fun (f,i) => pending i || says (Extend.rest pending) f.body

variable {p : Program} {s : Foundation} {pending : Nat → Bool} {u : Plan}
    {M N : Meaning}

theorem independent (valid : Valid p s) (ok : closed p s.known pending u = true)
    (left : Extend.Holds p (Extend.rest pending) M)
    (right : Extend.Holds p (Extend.rest pending) N) :
    Same M N (fun j => Residual.declared p j && Extend.rest pending j) := by
  obtain ⟨check,covered⟩ := Bool.and_eq_true_iff.mp ok
  have other := Independent.transfer covered right M
  have eq := determined valid check left other (by
    intro i raw
    have yes := (Bool.and_eq_true_iff.mp raw).2
    exact ⟨(if_pos yes).symm,(if_pos yes).symm⟩)
  intro i raw
  obtain ⟨hit,take⟩ := Bool.and_eq_true_iff.mp raw
  obtain ⟨a,h⟩ := Independent.keep pending M N i take
  exact ⟨(eq i hit).1.trans a,(eq i hit).2.trans h⟩

theorem existsMeaning (valid : Valid p s) (ok : closed p s.known pending u = true) :
    ∃ M, Extend.Holds p (Extend.rest pending) M :=
  ⟨_,(solved valid (Bool.and_eq_true_iff.mp ok).1 s.answers).1⟩

open Package
variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def verifyAt (r : Replay α) (d : Defined.Derivation) (pending : Nat → Bool) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  let known := fun i => (Digits.code p i).isSome
  guard (check p known pending u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d pending u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      ((∃ M, Follows p M) ↔ ∃ b, Extend.Holds p pending (fill p (Digits.foundation p) pending u b)) ∧
      (∀ [M : Meaning], Follows p M → Package.Correct p) := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,called,levels,proofs⟩ := passed
  have valid : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,valid,possible (Digits.valid q) scan,
    fun follow => correctOfSettled called levels (valid follow)⟩

#print axioms existsMeaning
#print axioms independent
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Foundation
