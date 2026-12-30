import DataRankedFinitePackage

/-! Add an independently interpreted subset to a checker that
    accepts arbitrary values on the remaining rows. Overlap with
    the still open rows is refused. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Supply
open Schema Package
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Check := Program → (Nat → Bool) → Plan → Bool

def Solvable (p : Program) (pending : Nat → Bool) : Prop :=
  ∀ b : Meaning, ∃ M, Extend.Holds p (Extend.rest pending) M ∧
    Same M b (fun i => Residual.declared p i && pending i)

def Sound (check : Check) : Prop :=
  ∀ {p pending u}, check p pending u = true → Solvable p pending

def add (check : Check) (known : Program → Nat → Bool) : Check :=
  fun p pending u => check p (Foundation.reserved (known p) pending) u &&
    p.specFns.zipIdx.all fun (_,i) => !(known p i && pending i)

variable {test : Check} {known : Program → Nat → Bool} {p : Program}
    {pending : Nat → Bool} {u : Plan}

theorem merge (base : Sound test) (model : Program → Meaning)
    (inside : ∀ {p i}, known p i = true → i < p.specFns.length)
    (prior : ∀ {p M}, Same M (model p) (known p) → Extend.Holds p (known p) M) :
    Sound (add test known) := by
  intro p pending u ok b
  obtain ⟨checked,apart⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨M,sat,kept⟩ := base checked (Independent.overlay (known p) (model p) b)
  have agree : Same M (model p) (known p) := by
    intro i take
    have hit : Residual.declared p i = true := decide_eq_true (inside take)
    obtain ⟨a,h⟩ := kept i (by simp [Foundation.reserved,hit,take])
    exact ⟨a.trans (if_pos take),h.trans (if_pos take)⟩
  refine ⟨M,?_,?_⟩
  · intro i f xs hit yes
    cases take : known p i with
    | true => exact prior agree i f xs hit take
    | false => exact sat i f xs hit (by simpa [Foundation.reserved,Extend.rest,take] using yes)
  · intro i chosen
    obtain ⟨hit,take⟩ := Bool.and_eq_true_iff.mp chosen
    have bound : i < p.specFns.length := of_decide_eq_true hit
    have row := List.all_eq_true.mp apart (p.specFns[i],i)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound))
    have miss : known p i = false := by simpa [take] using row
    obtain ⟨a,h⟩ := kept i (by simp [Foundation.reserved,hit,take])
    exact ⟨a.trans (if_neg (by simp [miss])),h.trans (if_neg (by simp [miss]))⟩

def complete (test : Check) (p : Program) (u : Plan) : Bool := test p (fun _ => false) u

theorem modeled (sound : Sound test) (ok : complete test p u = true) : ∃ M, Follows p M := by
  obtain ⟨M,holds,_⟩ := sound ok FiniteChain.empty
  exact ⟨M,fun i f xs hit => holds i f xs hit rfl⟩

variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def verifyAt (test : Check) (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (complete test p u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (sound : Sound test) (ok : verifyAt test r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,called,levels,proofs⟩ := passed
  have valid : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,valid,modeled sound scan,
    fun follow => correctOfSettled called levels (valid follow)⟩

#print axioms merge
#print axioms modeled
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Supply
