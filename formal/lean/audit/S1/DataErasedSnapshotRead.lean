import DataErasedDecimalVerify

/-! A snapshot of a repeated value still contains that value after a
    subsequent assignment. Follow the equalities of the saved version
    and check the bounds against the same version. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Snapshot
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 2500000

def bounds (a i : Term) := ((Term.int 0).le i).and (i.lt (.len a))

def sizeOfFill : Term → Option Nat
  | .bin .eq _ (.fill n _) => some n
  | _ => none

def reads (g : Obligation) : Bool :=
  match g.claim with
  | .bin .eq (.get _ a i) b =>
    decide (bounds a i ∈ g.hyps) && (g.hyps.filterMap sizeOfFill).any fun n =>
      decide (a ∈ g.hyps.foldl Table.extend [.fill n b])
  | _ => false

variable [Meaning] {p : Program} {ρ : Valuation} {a b i : Term} {ty : Ty}
    {n : Nat} {g : Obligation}

theorem repeated (same : a.val p ρ = (Term.fill n b).val p ρ)
    (within : (bounds a i).holds p ρ) : (Term.get ty a i).val p ρ = b.val p ρ := by
  simp only [bounds,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,Term.valLen,
    same,Term.valFill,Image.children,List.length_replicate,Image.numInt] at within
  have small : (i.val p ρ).num.toNat < n := by omega
  rw [Term.valGet,same,Term.valFill]
  simp [Image.children,nth,within.1,small]

theorem readValid (ok : reads g = true) : g.Valid p := by
  intro ρ _ facts
  unfold reads at ok
  split at ok <;> try contradiction
  rename_i ty a i b eq
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨bound,n,_,mem⟩ := ok
  have same := Table.connected (known := [.fill n b]) (v := (Term.fill n b).val p ρ)
    (by simp) facts a mem
  rw [eq,Term.holdsEq]
  exact repeated same (facts _ bound)

#print axioms repeated
#print axioms readValid
end Makoto.S1.Raw.Full.Goal.Erased.Snapshot
