import DataRankedPackage
import DataRankedExtension

/-! Combine the ranked and Workspace interpretations without claiming
    uniqueness where the equations do not imply it. Correctness still
    holds under every interpretation satisfying the equations. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open Package

variable {p : Program} {u : Plan} {M N : Meaning}

/-- The two routes cannot overlap. A global descent order would
    force agreement at minus one, contradicting the two solutions. -/
theorem unordered (ok : WorkspaceModel.recognized p = true) (r : Order) : ¬ Controlled p r := by
  intro ranked
  obtain ⟨m,n,left,right,diff⟩ := Workspace.distinct ok
  have bound : 1 < p.specFns.length := by
    unfold WorkspaceModel.recognized at ok
    split at ok <;> try contradiction
    rename_i f g both
    simp [both]
  exact diff [] (unique ranked left right 1 _ bound).1

namespace Combined

def accepts (p : Program) (u : Plan) := recognized p u || WorkspaceModel.recognized p

def Domain (p : Program) (i : Nat) (vs : List Image) : Prop :=
  WorkspaceModel.recognized p = false ∨ i = 0 ∨
    i = 1 ∧ ∃ xs n, 0 ≤ n ∧ vs = Workspace.args xs n

theorem existsMeaning (ok : accepts p u = true) : ∃ m, Follows p m := by
  rcases Bool.or_eq_true_iff.mp ok with ranked | other
  · exact Ranked.existsMeaning ranked
  obtain ⟨m,eq,_⟩ := Workspace.family other (fun _ => 0) (by simp)
  exact ⟨m,eq⟩

theorem agreement (ok : accepts p u = true) (a : Follows p M) (b : Follows p N)
    (i : Nat) (vs : List Image) (inside : i < p.specFns.length) (domain : Domain p i vs) :
    @Meaning.value M i vs = @Meaning.value N i vs ∧
      @Meaning.truth M i vs = @Meaning.truth N i vs := by
  rcases Bool.or_eq_true_iff.mp ok with ranked | other
  · exact unique (controlled ranked) a b i vs inside
  have left := (Workspace.equations other).mp a
  have right := (Workspace.equations other).mp b
  rcases domain with no | rfl | ⟨rfl,xs,n,lo,rfl⟩
  · rw [no] at other; contradiction
  · rw [left.2.2 0 _ (by decide),right.2.2 0 _ (by decide),left.1 vs,right.1 vs]
    exact ⟨rfl,rfl⟩
  · obtain ⟨val,truth⟩ := Workspace.domain other a b xs n lo
    exact ⟨val,propext truth⟩

def Correct (p : Program) : Prop :=
  (∃ m, Follows p m) ∧
    (∀ M N, Follows p M → Follows p N → ∀ i vs, i < p.specFns.length → Domain p i vs →
      @Meaning.value M i vs = @Meaning.value N i vs ∧
      @Meaning.truth M i vs = @Meaning.truth N i vs) ∧
    ∀ [m : Meaning], Follows p m → Package.Correct p

theorem allGoals (checked : accepts p u = true)
    (accepted : Calls.accepts handed p = true) (levels : layered p = true)
    (goals : AllGoals p) : Correct p :=
  ⟨existsMeaning checked,fun _ _ => agreement checked,
    fun follow => correctOfSettled accepted levels (goals follow)⟩

variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def verifyAt (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (accepts p u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧ Correct p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,accepted,levels,proofs⟩ := passed
  have settled : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,settled,allGoals scan accepted levels settled⟩

#print axioms unordered
#print axioms agreement
#print axioms allGoals
#print axioms correct
end Combined
end Makoto.S1.Raw.Full.Goal.Ranked
