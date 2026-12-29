import DataRankedExtend
import DataRankedPackage

/-! Solve the ranked equations wherever they occur in the original
    table. The remaining equations may also call the solved functions.
    Their bodies must therefore use the completed interpretation. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Residual
open Schema Extend
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def declared (p : Program) (i : Nat) : Bool := decide (i < p.specFns.length)

def check (p : Program) (fixed : Nat → Bool) (u : Plan) : Bool :=
  scanRest p fixed u && p.specFns.all fun f => says (declared p) f.body

@[reducible] noncomputable def fill (p : Program) (fixed : Nat → Bool) (u : Plan) (b : Meaning) : Meaning :=
  Extend.model p fixed b (u.rank p)

variable {p : Program} {fixed : Nat → Bool} {u : Plan} {M N : Meaning}

theorem checked (ok : check p fixed u = true) : Free p fixed (u.rank p) :=
  scanned (Bool.and_eq_true_iff.mp ok).1

theorem solved (ok : check p fixed u = true) (b : Meaning) :
    Extend.Holds p (rest fixed) (fill p fixed u b) ∧ Same (fill p fixed u b) b fixed :=
  ⟨Extend.solved (checked ok) b,Extend.same _ _ _ _⟩

theorem determined (ok : check p fixed u = true) (base : Same M N fixed)
    (left : Extend.Holds p (rest fixed) M) (right : Extend.Holds p (rest fixed) N) :
    Same M N (declared p) := by
  intro i inside
  have eq := fun xs => uniqueRest (checked ok) base left right i xs (of_decide_eq_true inside)
  exact ⟨funext fun xs => (eq xs).1,funext fun xs => (eq xs).2⟩

theorem matchesModel (ok : check p fixed u = true) (valid : Follows p M) :
    Same (fill p fixed u M) M (declared p) :=
  determined ok (solved ok M).2 (solved ok M).1 (fun i f xs hit _ => valid i f xs hit)

theorem necessary (ok : check p fixed u = true) (valid : Follows p M) :
    Extend.Holds p fixed (fill p fixed u M) := by
  intro i f xs hit chosen
  obtain ⟨val,truth⟩ := (solved ok M).2 i chosen
  have covered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 f (List.mem_of_getElem? hit)
  have eq := (matchesModel ok valid).mean (p := p) f.body (.given f xs) covered
  rw [val,truth,eq]
  exact valid i f xs hit

theorem possible (ok : check p fixed u = true) :
    (∃ M, Follows p M) ↔ ∃ b, Extend.Holds p fixed (fill p fixed u b) := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨M,necessary ok h⟩
  · rintro ⟨b,h⟩
    exact ⟨_,(Extend.complete (checked ok)).mpr h⟩

open Package
variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def verifyAt (r : Replay α) (d : Defined.Derivation) (fixed : Nat → Bool) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (check p fixed u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d fixed u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      ((∃ M, Follows p M) ↔ ∃ b, Extend.Holds p fixed (fill p fixed u b)) ∧
      ∀ b, Extend.Holds p fixed (fill p fixed u b) →
        Follows p (fill p fixed u b) ∧ @Package.Correct (fill p fixed u b) p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,called,levels,proofs⟩ := passed
  have valid : AllGoals q := fun follows => Defined.complete follows proofs
  refine ⟨uniqueAt read,valid,possible scan,?_⟩
  intro b residual
  have all := (Extend.complete (checked scan)).mpr residual
  letI : Meaning := fill q fixed u b
  exact ⟨all,correctOfSettled called levels (valid all)⟩

#print axioms solved
#print axioms determined
#print axioms matchesModel
#print axioms necessary
#print axioms possible
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Residual
