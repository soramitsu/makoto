import ChainReach
import MultiModels

/-! Instantiate the symbolic layout at an arbitrary admissible counter.
Every site can be tested in isolation after an arbitrary prefix. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

open Multi (Cell zeros scalar bit envOf fills_append full fit array_zero)

variable {ρ : Env} {q : Shape} {l v d i k a j : Nat} {s : Cursor}
  {vs : Vars} {hs : Facts}

def triples (q : Shape) : List Cell :=
  [{bytes := zeros q.n},{bytes := zeros q.m},{bytes := zeros q.r}]

def Shape.model (q : Shape) (xs : List Cell) (k : Nat) :=
  envOf (xs ++ probe q.sizes k q.calls)

def branchCells (q : Shape) (k : Nat) :=
  triples q ++ [scalar k,scalar 0,bit true]

def loopCells (q : Shape) (a k : Nat) :=
  triples q ++ [scalar 0,scalar 0,scalar 0] ++ triples q ++
    [scalar a,bit true,scalar k,scalar k]

def recCells (q : Shape) (a k : Nat) :=
  triples q ++ [scalar a,scalar 0,bit true,scalar k]

theorem Shape.reach {xs : List Cell}
    (bound : q.Bounded) (good : Valid (emit s q.calls vs hs))
    (small : k < 2^64) (width : xs.length = s.base)
    (pre : ∀ u, Holds (pick (q.model xs k) u) hs)
    (idx : (q.model xs k).ints s.idx = ↑k) (x : (q.model xs k).ints 4 = 0)
    (roots : Zero (q.model xs k) q.sizes s.root) :
    (∀ g ∈ q.calls, g.Fits q.sizes (k+1)) ∧
      ∃ u, Holds (pick (q.model xs k) u) (hs ++ traceFacts s q.calls) := by
  apply probes bound.2.2.2.2.2 small good (fun u _ => pre u) x idx roots
  rw [← width]
  simpa only [Nat.zero_add] using (fills_append.mp (full (xs ++ probe q.sizes k q.calls))).2

theorem branch_facts (lt : k < l) (small : l < 2^64) :
    ∀ u, Holds (pick (q.model (branchCells q k) k) u) (branchStart q l ++ [test 5 true]) :=
  fun _ => branch_iff.mpr ⟨⟨⟨array_zero _,array_zero _,array_zero _,fit (Nat.lt_trans lt small),
    by change Word 8 0; unfold Word; decide⟩,(decide_eq_true (Int.ofNat_lt.mpr lt)).symm⟩,rfl⟩

theorem loop_facts (pos : 0 < a) (le : a ≤ v) (small : v < 2^64) (step : d ≤ a) :
    ∀ u, Holds (pick (q.model (loopCells q a (a-d)) (a-d)) u) (body q l v d) := by
  intro u
  have fitK := fit (k := a-d) (by omega)
  have z := fit (k := 0) (by decide)
  refine loop_iff.mpr ⟨⟨⟨?_,array_zero _,array_zero _,array_zero _,fit (k := a) (by omega),Int.ofNat_le.mpr le,
    (decide_eq_true (show (a : Int) > 0 by omega)).symm,rfl⟩,Int.ofNat_sub step,fitK⟩,rfl,fitK⟩
  exact ⟨⟨⟨array_zero _,array_zero _,array_zero _,z,by change Word 8 0; unfold Word; decide⟩,
    Int.natCast_nonneg _⟩,rfl,z⟩

theorem rec_facts (pos : 0 < a) (le : a ≤ l) (small : l < 2^64) (step : d ≤ a) :
    ∀ u, Holds (pick (q.model (recCells q a (a-d)) (a-d)) u) (recTest q l ++ asNum 6 (dec 3 d)) := by
  intro u
  exact recur_iff.mpr ⟨⟨⟨⟨⟨array_zero _,array_zero _,array_zero _,fit (k := a) (by omega),
    by change Word 8 0; unfold Word; decide⟩,Int.ofNat_le.mpr le⟩,
    (decide_eq_true (show (a : Int) > 0 by omega)).symm⟩,rfl⟩,Int.ofNat_sub step,
    fit (k := a-d) (by omega)⟩

def sample (q : Shape) (dst i k : Nat) (flag : Bool) : Env where
  ints j := if j = 3 ∨ j = 5 then i else if j = 9 then k else 0
  lists j := if j = 0 ∨ j = dst then zeros q.n else
    if j = 1 ∨ j = dst+1 then zeros q.m else zeros q.r
  flags _ := flag

variable {flag : Bool} {dst : Nat}

theorem sample_input (off : 2 < dst) (small : i < 2^64) :
    Input (sample q dst i k flag) q := by
  have m : (sample q dst i k flag).lists 1 = zeros q.m := by simp [sample,show 1 ≠ dst by omega]
  have r : (sample q dst i k flag).lists 2 = zeros q.r := by
    simp [sample,show 2 ≠ dst by omega,show 2 ≠ dst+1 by omega]
  exact ⟨array_zero _,m.symm ▸ array_zero _,r.symm ▸ array_zero _,fit small,
    by change Word 8 0; unfold Word; decide⟩

theorem sample_init (small : i < 2^64) (lim : i ≤ l) :
    Init (sample q 6 i k flag) q l :=
  ⟨⟨sample_input (by decide) small,Int.ofNat_le.mpr lim⟩,rfl,fit small⟩

theorem exit_sizes {rs : Nat → Nat} {vsFacts : Facts} (off : 2 < dst)
    (done : ∀ τ, Holds τ (hs ++ joined rs dst vsFacts) →
      Lengths τ (triple q.sizeP q.sizeQ q.sizeR) (fun i => dst+i))
    (pre : Holds (sample q dst i 0 false) hs) :
    q.sizeP = q.n ∧ q.sizeQ = q.m ∧ q.sizeR = q.r := by
  have arms : Holds (sample q dst i 0 false) (joined rs dst vsFacts) := by
    rw [joined_iff]
    simp [sample,show 1 ≠ dst by omega,show 2 ≠ dst by omega,show 2 ≠ dst+1 by omega]
  have h := lengths_iff.mp (done _ (holds_append.mpr ⟨pre,arms⟩))
  simp [sample,zeros] at h
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem loop_cut (le : k ≤ v) (small : k < 2^64) (flag : Bool) (eq : flag = decide (k > 0)) :
    Holds (sample q 6 0 k flag) (cut q l v flag) := by
  refine cut_iff.mpr ⟨sample_init (by decide) (Nat.zero_le _),array_zero _,array_zero _,array_zero _,
    fit small,Int.ofNat_le.mpr le,?_,rfl⟩
  change flag = decide ((k : Int) > 0)
  simp [eq]

end Makoto.S1.Chain
