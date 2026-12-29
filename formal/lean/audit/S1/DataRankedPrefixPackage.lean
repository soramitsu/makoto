import DataRankedFreedom
import DataRankedCombined

/-! Model the first n definitions independently, then extend each
    interpretation to all later equations. Check the ordinary static
    and goal tables on the full package. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Prefix
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open Package

variable {p : Program} {n : Nat} {u : Plan} {α : Type} {r : Replay α}
    {d : Defined.Derivation} {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def accepts (p : Program) (n : Nat) (u : Plan) : Bool :=
  check p n u && (Combined.accepts (part p n) u || Laws.modeled (part p n) u.level)

theorem modeled (ok : accepts p n u = true) : ∃ m, Follows (part p n) m := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with ranked | prior
  · exact Combined.existsMeaning ranked
  · exact Laws.existsMeaning prior

def Correct (p : Program) (n : Nat) : Prop :=
  (∃ m, Follows p m) ∧
  (∀ b, Follows (part p n) b → ∃ m, Follows p m ∧ Same m b (fixed n)) ∧
  (∀ M N, Follows p M → Follows p N → Same M N (fixed n) → Same M N (fixed p.specFns.length)) ∧
  ∀ [m : Meaning], Follows p m → Package.Correct p

theorem allGoals (checked : check p n u = true) (model : ∃ m, Follows (part p n) m)
    (called : Calls.accepts handed p = true) (levels : layered p = true)
    (goals : AllGoals p) : Correct p n := by
  refine ⟨(possible checked).mpr model,fun _ => extend checked,?_,
    fun follow => correctOfSettled called levels (goals follow)⟩
  intro M N a b eq i hit
  have all := fun xs => unique checked eq a b i xs (of_decide_eq_true hit)
  exact ⟨funext fun xs => (all xs).1,funext fun xs => (all xs).2⟩

def verifyAt (r : Replay α) (d : Defined.Derivation) (n : Nat) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (accepts p n u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d n u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧ Correct p n := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,called,levels,proofs⟩ := passed
  have valid : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,valid,
    allGoals (Bool.and_eq_true_iff.mp scan).1 (modeled scan) called levels valid⟩

#print axioms modeled
#print axioms allGoals
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Prefix
