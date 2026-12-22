import SplitMixGoals
import GridCuts
import SignedSliceRows

/-! Read the six signed domains and cast equalities from their actual
slots. Rank obligations use different generations for inner and outer
loop exits. -/
namespace Makoto.S1.SplitMix
open Projection
open Cross (asNum_iff bounds_iff array_ok)
open SignedSlice (bounds Bounds signed_iff cast_iff eval_literal)
set_option maxHeartbeats 1200000

variable {ρ : Env} {q : Shape} {r u i : Nat}

def inputsAt (ρ : Env) : Values :=
  ⟨ρ.ints 6,ρ.ints 7,ρ.ints 8,ρ.ints 9,ρ.ints 10,ρ.ints 11⟩

def Entry (q : Shape) (ρ : Env) :=
  Projection.Array q.n0 (ρ.lists 0) ∧ Projection.Array q.n1 (ρ.lists 1) ∧
  Projection.Array q.n2 (ρ.lists 2) ∧ Word 64 (ρ.ints 3) ∧ Word 8 (ρ.ints 4) ∧
  Word 64 (ρ.ints 5) ∧ ρ.ints 3 ≤ q.u ∧ ρ.ints 5 ≤ q.v ∧ q.Input (inputsAt ρ)

theorem entry_iff : Holds ρ q.entry ↔ Entry q ρ := by
  simp only [Shape.entry,holds_append,bounds,holds_cons,holds_nil,array_ok,signed_iff,
    word_iff,Cross.less,E.eval,eval_literal,Entry,Shape.Input,inputsAt,Bounds.Has,and_true]
  grind

theorem casts_iff :
    Holds ρ (q.casts i) ↔ Entry q ρ ∧
      ∀ k < i, ρ.ints (12+k) = ρ.ints (6+k) ∧ Word 64 (ρ.ints (12+k)) := by
  induction i with
  | zero => simp [Shape.casts,entry_iff]
  | succ i ih =>
    rw [Shape.casts,holds_append,ih,cast_iff]
    constructor
    · rintro ⟨⟨h,old⟩,now⟩
      refine ⟨h,fun k lt => ?_⟩
      by_cases eq : k = i
      · exact eq.symm ▸ now
      exact old k (by omega)
    exact fun ⟨h,all⟩ => ⟨⟨h,fun k lt => all k (by omega)⟩,all i (by omega)⟩

theorem conversions_iff : Valid q.conversions ↔
    ∀ i < 6, ∀ e, Holds e (q.casts i) → Word 64 (e.ints (6+i)) := by
  constructor
  · intro valid k lt e h
    exact (word_iff e 64 (.iv (6+k))).mp
      (valid _ (List.mem_map_of_mem (List.mem_range.mpr lt)) e h)
  intro all row mem
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
  exact fun e h => (word_iff e 64 (.iv (6+k))).mpr (all k (List.mem_range.mp hit) e h)

theorem realize_casts (valid : Valid q.conversions) (start : Entry q ρ)
    (same : ∀ k < 6, ρ.ints (12+k) = ρ.ints (6+k)) : Holds ρ (q.casts 6) := by
  suffices ∀ i ≤ 6, Holds ρ (q.casts i) from this 6 (by decide)
  intro i le
  induction i with
  | zero => exact entry_iff.mpr start
  | succ k ih =>
    have prior := ih (by omega)
    have term := same k (by omega)
    exact holds_append.mpr ⟨prior,cast_iff.mpr ⟨term,term.symm ▸
      conversions_iff.mp valid k (by omega) ρ prior⟩⟩

theorem outer_info (h : Holds ρ q.middle) :
    (Cross.less 24 q.u).eval ρ 0 ∧ (Cross.rank 21 24).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints 24 = ↑n ∧ n < q.u := by
  obtain ⟨out,step⟩ := holds_append.mp (holds_append.mp h).1
  exact Grid.decrease (holds_append.mp out).2 step

theorem inner_info (h : Holds ρ q.body) :
    (Cross.less 31 q.v).eval ρ 0 ∧ (Cross.rank 28 31).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints 31 = ↑n ∧ n < q.v := by
  obtain ⟨inside,step⟩ := holds_append.mp h
  exact Grid.decrease (holds_append.mp inside).2 step

theorem middle_at {b : Bool} (h : Holds ρ (q.inner b)) : Holds ρ q.middle :=
  (holds_append.mp (holds_append.mp h).1).1

theorem conversions_at (h : Holds ρ q.middle) : Holds ρ (q.casts 6) := by
  have out := (holds_append.mp (holds_append.mp h).1).1
  exact (holds_append.mp (holds_append.mp (holds_append.mp out).1).1).1

theorem Shape.control_valid : Valid q.control := by
  simp only [control,valid_cons,valid_nil,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e h
    obtain ⟨pre,init⟩ := holds_append.mp h
    have := (casts_iff.mp pre).1.2.2.2.2.2.2.1
    have eq : e.ints 18 = e.ints 3 := (asNum_iff.mp init).1
    change e.ints 18 ≤ q.u
    omega
  · exact fun _ h => (outer_info (middle_at h)).1
  · exact fun _ h => (outer_info (middle_at (holds_append.mp h).1)).2.1
  · exact fun _ h => Grid.dec_word (holds_append.mp h).2
  · intro e h
    have := (casts_iff.mp (conversions_at h)).1.2.2.2.2.2.2.2.1
    have eq : e.ints 25 = e.ints 5 := (asNum_iff.mp (holds_append.mp h).2).1
    change e.ints 25 ≤ q.v
    omega
  · exact fun _ h => (inner_info (holds_append.mp (holds_append.mp h).1).1).1
  · exact fun _ h =>
      (inner_info (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1).2.1
  exact fun _ h => Grid.dec_word (holds_append.mp h).2

theorem arg_iff :
    Holds ρ (argFacts r u i) ↔
      ((ρ.ints u = ρ.ints 32 + ρ.ints i ∧ Word 64 (ρ.ints u)) ∧
       (ρ.ints (u+1) = ρ.ints 32 + ρ.ints (i+1) ∧ Word 64 (ρ.ints (u+1)))) ∧
      (ρ.ints (u+2) = ρ.ints u ∧ Word 64 (ρ.ints (u+2))) ∧
      (ρ.ints (u+3) = ρ.ints (u+1) ∧ Word 64 (ρ.ints (u+3))) ∧
      ρ.ints (u+2) ≤ ρ.ints (u+3) ∧ ρ.ints (u+3) ≤ (ρ.lists r).length := by
  simp only [argFacts,holds_append,asNum_iff,bounds_iff,endpoint,E.eval]

end Makoto.S1.SplitMix
