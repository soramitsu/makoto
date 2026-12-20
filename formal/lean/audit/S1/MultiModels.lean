import MultiProbe
import MultiOuter

/-! Instantiate the symbolic layout at an arbitrary admissible counter.
The mandatory first call checks both dynamic bounds. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {ρ : Env} {q : Shape} {l v d i k a j : Nat} {s : Cursor}
  {vs : Vars} {hs : Facts}

theorem fit (small : k < 2^64) : Word 64 k := by unfold Word; omega

theorem array_zero (n : Nat) : Array n (zeros n) :=
  ⟨List.length_replicate,zero_bytes n⟩

def Shape.model (q : Shape) (xs : List Cell) (k : Nat) :=
  envOf (xs ++ q.code.probe q.n q.m k)

def branchCells (q : Shape) (k : Nat) :=
  arrays q.n q.m ++ [scalar k,scalar 0,bit true]

def loopCells (q : Shape) (a k : Nat) :=
  arrays q.n q.m ++ [scalar 0,scalar 0,scalar 0] ++ arrays q.n q.m ++
    [scalar a,bit true,scalar k,scalar k]

def recCells (q : Shape) (a k : Nat) :=
  arrays q.n q.m ++ [scalar a,scalar 0,bit true,scalar k]

theorem Shape.reach {xs : List Cell}
    (bound : q.Bounded) (good : Valid ((q.code.gen i s).emit vs hs))
    (small : k < 2^64) (width : xs.length = s.base)
    (pre : Holds (q.model xs k) hs) (idx : (q.model xs k).ints i = ↑k)
    (roots : Zero (q.model xs k) q.n q.m s.root) :
    Holds (q.model xs k) (hs ++ (q.code.gen i s).facts) ∧
      (k = 0 → q.code.fits q.n q.m = true) ∧ k < q.n ∧ k < q.m := by
  have lay : Fills (q.model xs k) s.base (q.code.probe q.n q.m k) := by
    rw [← width]
    simpa only [Nat.zero_add] using (fills_append.mp (full (xs ++ q.code.probe q.n q.m k))).2
  obtain ⟨after,_,fits⟩ := Code.probe_ok bound.2.2.2 small good pre idx roots lay
  obtain ⟨_,_,left,right⟩ := sample_ok (fixed := none) (by decide) small
    (ArrayCall.valid_append.mp good).1 pre idx roots (fills_append.mp lay).1
  exact ⟨holds_append.mpr ⟨pre,after⟩,fits,left,right⟩

theorem branch_facts (lt : k < l) (small : l < 2^64) :
    Holds (q.model (branchCells q k) k) (branchStart q l ++ [test 4 true]) :=
  branch_iff.mpr ⟨⟨⟨array_zero _,array_zero _,fit (Nat.lt_trans lt small),
    by change Word 8 0; unfold Word; decide⟩,(decide_eq_true (Int.ofNat_lt.mpr lt)).symm⟩,rfl⟩

theorem loop_facts (pos : 0 < a) (le : a ≤ v) (small : v < 2^64) (step : d ≤ a) :
    Holds (q.model (loopCells q a (a-d)) (a-d)) (body q l v d) := by
  have fitK := fit (k := a-d) (by omega)
  have z := fit (k := 0) (by decide)
  refine loop_iff.mpr ⟨⟨⟨?_,array_zero _,array_zero _,fit (k := a) (by omega),Int.ofNat_le.mpr le,
    (decide_eq_true (show (a : Int) > 0 by omega)).symm,rfl⟩,Int.ofNat_sub step,fitK⟩,rfl,fitK⟩
  exact ⟨⟨⟨array_zero _,array_zero _,z,by change Word 8 0; unfold Word; decide⟩,
    Int.natCast_nonneg _⟩,rfl,z⟩

theorem rec_facts (pos : 0 < a) (le : a ≤ l) (small : l < 2^64) (step : d ≤ a) :
    Holds (q.model (recCells q a (a-d)) (a-d)) (recTest q l ++ asNum 5 (dec 2 d)) := by
  exact recur_iff.mpr ⟨⟨⟨⟨⟨array_zero _,array_zero _,fit (k := a) (by omega),
    by change Word 8 0; unfold Word; decide⟩,Int.ofNat_le.mpr le⟩,
    (decide_eq_true (show (a : Int) > 0 by omega)).symm⟩,rfl⟩,Int.ofNat_sub step,
    fit (k := a-d) (by omega)⟩

def sample (q : Shape) (dst i k : Nat) (flag : Bool) : Env where
  ints j := if j = 2 ∨ j = 4 then i else if j = 7 then k else 0
  lists j := if j = 0 ∨ j = dst then zeros q.n else zeros q.m
  flags _ := flag

variable {flag : Bool} {dst : Nat}

theorem sample_input (off : 1 < dst) (small : i < 2^64) :
    Input (sample q dst i k flag) q := by
  have m : (sample q dst i k flag).lists 1 = zeros q.m := by simp [sample,show 1 ≠ dst by omega]
  exact ⟨array_zero _,m.symm ▸ array_zero _,fit small,by change Word 8 0; unfold Word; decide⟩

theorem sample_init (small : i < 2^64) (lim : i ≤ l) :
    Init (sample q 5 i k flag) q l :=
  ⟨⟨sample_input (by decide) small,Int.ofNat_le.mpr lim⟩,rfl,fit small⟩

theorem exit_sizes {r : Nat} {vsFacts : Facts} (off : 1 < dst)
    (done : ∀ τ, Holds τ (hs ++ join 4 0 r dst vsFacts) → Lengths τ q.sizeP q.sizeQ dst)
    (pre : Holds (sample q dst i 0 false) hs) : q.sizeP = q.n ∧ q.sizeQ = q.m := by
  have same : Same (sample q dst i 0 false) dst 0 := by
    simp [Same,sample,show 1 ≠ dst by omega]
  have h := done _ (holds_append.mpr ⟨pre,join_iff.mpr
    ⟨fun yes => False.elim (Bool.false_ne_true yes),fun _ => same⟩⟩)
  simp [Lengths,sample,zeros] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem loop_cut (le : k ≤ v) (small : k < 2^64) (flag : Bool) (eq : flag = decide (k > 0)) :
    Holds (sample q 5 0 k flag) (cut q l v flag) := by
  refine cut_iff.mpr ⟨sample_init (by decide) (Nat.zero_le _),array_zero _,array_zero _,
    fit small,Int.ofNat_le.mpr le,?_,rfl⟩
  change flag = decide ((k : Int) > 0)
  simp [eq]

end Makoto.S1.Multi
