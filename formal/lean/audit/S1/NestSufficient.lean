import NestCuts

/-! The guard checks both loads before either call. Their actual
outcomes affect the run, while both arms must be valid for arbitrary
values of these two distinct arrays at the cut. -/
namespace Makoto.S1.Nest
open Projection
open Forest (Lengths array_size_bound)

variable {q : Shape} {s : Scope} {ρ : Env} {a : Load} {ds : List Layer}
  {u site t : Nat} {vs : Cross.Vars} {hs : Cross.Facts} {b : Bool}

theorem Load.valid_rows (small : ∀ n ∈ q.sizes, n ≤ 65535) (root : a.root < q.sizes.length)
    (pre : ∀ τ, Holds τ hs → Lengths τ q.sizes s.root ∧
      ∃ k v, Grid.Point τ s.last s.sum k v ∧ a.Fits q.sizes k v) :
    Valid (a.rows s u site t vs hs) := by
  simp only [rows,valid_cons,valid_nil,and_true]
  constructor
  · intro τ h
    obtain ⟨_,k,v,pt,fit⟩ := pre τ h
    have := array_size_bound small root
    apply (word_iff _ _ (a.index.term s.last s.sum)).mpr
    rw [Grid.Index.eval_term _ pt]
    unfold Fits at fit
    unfold Word
    omega
  intro τ h
  obtain ⟨before,sum⟩ := holds_append.mp h
  obtain ⟨lens,k,v,pt,fit⟩ := pre τ before
  change τ.ints u < (τ.lists (s.root a.root)).length
  rw [(Cross.asNum_iff.mp sum).1,Grid.Index.eval_term _ pt,lens _ root]
  exact Int.ofNat_lt.mpr fit

theorem first_prefix (h : Holds ρ (s.firstFacts q)) : Holds ρ s.hs :=
  (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1

theorem arm_prefix (h : Holds ρ (s.arm q b)) : Holds ρ s.hs :=
  first_prefix (holds_append.mp (holds_append.mp h).1).1

theorem Prepared.more (bound : q.Bounded) (pre : Prepared q s []) : Valid (s.moreRows q) := by
  have tiny := bound.1
  have ok := bound.2.2.2.2.2.2.2.2.2.2.2
  unfold Scope.moreRows
  cases h : q.extra with
  | none => exact valid_nil
  | some e =>
    rw [Shape.ExtraOK,h] at ok
    refine ArrayCall.valid_append.mpr
      ⟨Load.valid_rows (q := q) tiny ok.1.1 ?_,Load.valid_rows (q := q) tiny ok.2.1.1 ?_⟩
    · intro τ hyps
      obtain ⟨_,len,k,v,pt,fit⟩ := pre τ (first_prefix (holds_append.mp hyps).1)
      rw [Shape.Accept] at fit
      have extra := fit.2.2.2.2
      rw [Shape.ExtraFits,h] at extra
      exact ⟨len,k,v,pt,extra.1⟩
    intro τ hyps
    obtain ⟨_,len,k,v,pt,fit⟩ := pre τ (first_prefix (holds_append.mp (holds_append.mp hyps).1).1)
    rw [Shape.Accept] at fit
    have extra := fit.2.2.2.2
    rw [Shape.ExtraFits,h] at extra
    exact ⟨len,k,v,pt,extra.2⟩

theorem Prepared.leaf (bound : q.Bounded) (pre : Prepared q s []) : Valid (s.leaf q) := by
  have extra := pre.more bound
  obtain ⟨tiny,_,_,_,_,left,right,_,yes,no,_⟩ := bound
  refine ArrayCall.valid_append.mpr ⟨ArrayCall.valid_append.mpr
    ⟨ArrayCall.valid_append.mpr ⟨Load.valid_rows (q := q) tiny left.1 ?_,
      Load.valid_rows (q := q) tiny right.1 ?_⟩,extra⟩,
    ArrayCall.valid_append.mpr
    ⟨Grid.Call.rows_valid tiny yes ?_,Grid.Call.rows_valid tiny no ?_⟩⟩
  · intro τ h
    obtain ⟨_,len,k,v,pt,fit⟩ := pre τ h
    rw [Shape.Accept] at fit
    exact ⟨len,k,v,pt,fit.1⟩
  · intro τ h
    obtain ⟨_,len,k,v,pt,fit⟩ := pre τ (holds_append.mp h).1
    rw [Shape.Accept] at fit
    exact ⟨len,k,v,pt,fit.2.1⟩
  · intro τ h
    obtain ⟨_,len,k,v,pt,fit⟩ := pre τ (arm_prefix h)
    rw [Shape.Accept] at fit
    exact ⟨len,k,v,pt,fit.2.2.1⟩
  intro τ h
  obtain ⟨_,len,k,v,pt,fit⟩ := pre τ (arm_prefix h)
  rw [Shape.Accept] at fit
  exact ⟨len,k,v,pt,fit.2.2.2.1⟩

theorem Prepared.steps (bound : q.Bounded) (pre : Prepared q s ds) :
    Valid (Scope.steps q s ds) := by
  induction ds generalizing s with
  | nil => exact Prepared.leaf bound pre
  | cons d ds ih => exact ArrayCall.valid_append.mpr ⟨pre.control,ih pre.push⟩

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.core :=
  ArrayCall.valid_append.mpr ⟨Chain.helper_valid,Prepared.steps bound (first_prepared safe)⟩

end Makoto.S1.Nest
