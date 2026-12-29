import HostMixedReceiptPiece

/-! Give each observed integer term one fresh scalar name. The
    simultaneous valuation extension keeps all existing names and
    every bound variable unchanged. No substitutions are made under
    binders. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Fields

def nameAt (n i : Nat) : Var := ⟨n+i,.MathInt,.result⟩

def introduce (n : Nat) (xs : List Term) : List Var :=
  xs.zipIdx.map fun x => nameAt n x.2

def shadow (n : Nat) (xs : List Term) : Term → Term
  | .bin op a b => .bin op (shadow n xs a) (shadow n xs b)
  | .test k x => .test k (shadow n xs x)
  | .not x => .not (shadow n xs x)
  | .neg x => .neg (shadow n xs x)
  | t => if t ∈ xs then .var (nameAt n (xs.idxOf t)).name else t

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {vs : List Var} {n : Nat} {xs : List Term}

noncomputable def extend (p : Schema.Program) (ρ : Valuation) (n : Nat) (xs : List Term) : Valuation
  | .free i ty =>
    if i < n then ρ (.free i ty) else
      ((xs[i-n]?).map fun t => t.val p ρ).getD .unit
  | .bound i => ρ (.bound i)

theorem unchanged : Agree n ρ (extend p ρ n xs) :=
  ⟨fun _ _ h => by simp only [extend,if_pos h],fun _ => rfl⟩

theorem atFresh {i : Nat} {t : Term} (hit : xs[i]? = some t) :
    extend p ρ n xs (nameAt n i).name = t.val p ρ := by
  simp [extend,nameAt,hit,show ¬ n+i < n by omega]

omit [Meaning] in
theorem index {t : Term} (mem : t ∈ xs) : xs[xs.idxOf t]? = some t := by
  induction xs with
  | nil => contradiction
  | cons x ys ih =>
    by_cases same : x = t
    · subst x; simp
    have ne : (x == t) = false := by simp [same]
    rw [List.idxOf_cons,ne]
    exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

theorem extended (old : Appropriate p ρ vs) (bounded : ∀ v ∈ vs, v.id < n)
    (typed : ∀ t ∈ xs, Fit p false .MathInt (t.val p ρ)) :
    Appropriate p (extend p ρ n xs) (vs ++ introduce n xs) := by
  intro v mem
  rcases List.mem_append.mp mem with prev | added
  · rw [Var.name,← (unchanged (n := n) (xs := xs) (ρ := ρ) (p := p)).1 v.id v.ty (bounded v prev)]
    exact old v prev
  obtain ⟨⟨t,i⟩,atIndex,rfl⟩ := List.mem_map.mp added
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp atIndex
  rw [atFresh hit]
  exact typed t (List.mem_of_getElem? hit)

theorem leaf {t : Term} (low : t.low n = true)
    (values : ∀ a ∈ xs, ¬a.holds p ρ) :
    (if t ∈ xs then Term.var (nameAt n (xs.idxOf t)).name else t).sem p (extend p ρ n xs) =
      t.sem p ρ := by
  split
  · rename_i inside
    apply Prod.ext
    · exact atFresh (index inside)
    exact propext (iff_false_intro (values t inside)).symm
  exact (Term.stable low unchanged).symm

theorem same {t : Term} (low : t.low n = true)
    (values : ∀ a ∈ xs, ¬a.holds p ρ) :
    (shadow n xs t).sem p (extend p ρ n xs) = t.sem p ρ := by
  induction t <;> try exact leaf low values
  case bin op a b ih jh =>
    rw [Term.low,Bool.and_eq_true] at low
    simp only [shadow,Term.sem,ih low.1,jh low.2]
  case not a ih => simp only [shadow,Term.sem,ih low]
  case test k a ih => simp only [shadow,Term.sem,ih low]
  case neg a ih => simp only [shadow,Term.sem,ih low]

end Receipts.Fields

#print axioms Receipts.Fields.unchanged
#print axioms Receipts.Fields.atFresh
#print axioms Receipts.Fields.index
#print axioms Receipts.Fields.extended
#print axioms Receipts.Fields.leaf
#print axioms Receipts.Fields.same
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
