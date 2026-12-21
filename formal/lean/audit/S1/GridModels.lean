import GridCuts
import ForestModels

/-! Realize any admitted pair of cuts, even above the entry limits.
A uniform byte in all three generations of arrays also handles guards
that read a shared-only root. -/
namespace Makoto.S1.Grid
open Projection
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Forest (size)
open Chain (pick)

variable {ρ : Env} {q : Shape} {u i n k c x v : Nat} {ns js : List Nat}

def paint (x n : Nat) := List.replicate n (↑x : Int)
def palette (ns js : List Nat) (x : Nat) : List Cell :=
  js.map fun j => {bytes := paint x (size ns j)}

theorem paint_get (idx : i < n) : Makoto.Seq.get (paint x n) (↑i) = ↑x := by
  simp [Makoto.Seq.get,paint,List.getD,idx]

theorem paint_ok (small : x < 256) : Projection.Array n (paint x n) := by
  refine ⟨List.length_replicate,?_⟩
  intro j lo hi
  rw [paint,List.length_replicate] at hi
  have eq := paint_get (x := x) (n := n) (i := j.toNat) (by omega)
  rw [Int.toNat_of_nonneg lo] at eq
  rw [eq]
  unfold Word
  omega

theorem painted (h : Fills ρ u (palette ns js x)) (mem : i ∈ js) :
    ρ.lists (u + js.idxOf i) = paint x (size ns i) := by
  have atI : js[js.idxOf i]? = some i := by
    clear h
    induction js with
    | nil => contradiction
    | cons a as ih =>
      by_cases eq : i = a
      · simp [eq]
      · simp [List.idxOf_cons,show (a == i) = false by simp [Ne.symm eq],
          ih (by simpa [eq] using mem)]
  exact (h (js.idxOf i) {bytes := paint x (size ns i)}
    (by simp only [palette,List.getElem?_map,atI]; rfl)).2.2

theorem palette_ok (small : x < 256) (h : Fills ρ u (palette ns js x)) :
    CutAt ρ ns js u := by
  intro j mem
  rw [painted h mem]
  exact paint_ok small

def Shape.first (q : Shape) (x : Nat) :=
  palette q.sizes (List.range q.sizes.length) x ++ [scalar q.l,scalar 0,scalar q.m,scalar q.l]

theorem first_width : (q.first x).length = q.sizes.length+4 := by
  simp [Shape.first,palette]

theorem first_model (bound : q.Bounded) (small : x < 256) (h : Fills ρ 0 (q.first x)) :
    Holds ρ q.setup ∧ ρ.ints (q.sizes.length+3) = ↑q.l ∧ ρ.ints (q.sizes.length+1) = 0 ∧
    ρ.ints (q.sizes.length+2) = ↑q.m ∧
    ∀ i, i < q.sizes.length → ρ.lists i = paint x (size q.sizes i) := by
  rw [Shape.first,fills_append,Nat.zero_add,show
    (palette q.sizes (List.range q.sizes.length) x).length = q.sizes.length by simp [palette]] at h
  simp only [fills_cons,Cell.read,scalar] at h
  obtain ⟨xs,⟨a,_⟩,⟨b,_⟩,⟨d,_⟩,⟨e,_⟩,_⟩ := h
  have all (i : Nat) (lt : i < q.sizes.length) : ρ.lists i = paint x (size q.sizes i) := by
    simpa only [Nat.zero_add] using (xs i {bytes := paint x (size q.sizes i)} (by simp [palette,lt])).2.2
  refine ⟨setup_iff.mpr ?_,e,b,d,all⟩
  simp only [a,b,d,e]
  refine ⟨⟨?_,fit bound.2.1,by unfold Word; decide,fit bound.2.2.1,
    Int.le_refl _,Int.le_refl _⟩,True.intro,fit bound.2.1⟩
  intro j hj
  rw [Nat.zero_add,all j hj]
  exact paint_ok small

def cutCells (ns js : List Nat) (x c : Nat) :=
  palette ns js x ++ [scalar c,bit (decide (c > 0))]

theorem counter_model (small : x < 256) (le : c ≤ v) (lim : v < 2^64)
    (h : Fills ρ u (cutCells ns js x c)) :
    CutAt ρ ns js u ∧ Holds ρ (counter (u+js.length) v (decide (c > 0))) ∧
    ρ.ints (u+js.length) = ↑c := by
  rw [cutCells,fills_append,show (palette ns js x).length = js.length by simp [palette]] at h
  simp only [fills_cons,Cell.read,scalar,bit] at h
  obtain ⟨xs,⟨a,_⟩,⟨_,b,_⟩,_⟩ := h
  refine ⟨palette_ok small xs,counter_iff.mpr ?_,a⟩
  rw [a,b]
  exact ⟨fit (Nat.lt_of_le_of_lt le lim),Int.ofNat_le.mpr le,by simp,rfl⟩

def Shape.outerCells (q : Shape) (x c : Nat) :=
  q.first x ++ cutCells q.sizes q.cuts x c

theorem outer_width : (q.outerCells x c).length = q.outerSlot+2 := by
  simp [Shape.outerCells,first_width,cutCells,palette,Shape.outerSlot,Nat.add_assoc]

theorem outer_model (bound : q.Bounded) (small : x < 256) (le : c ≤ q.v)
    (h : Fills ρ 0 (q.outerCells x c)) :
    Holds ρ (q.outside (decide (c > 0))) ∧ ρ.ints q.outerSlot = ↑c ∧
    ρ.ints (q.sizes.length+2) = ↑q.m := by
  rw [Shape.outerCells,fills_append,Nat.zero_add,first_width] at h
  obtain ⟨entry,_,_,m,_⟩ := first_model bound small h.1
  obtain ⟨arr,step,eq⟩ := counter_model small le bound.2.2.2.1 h.2
  exact ⟨holds_append.mpr ⟨holds_append.mpr ⟨entry,cutFacts_iff.mpr arr⟩,step⟩,eq,m⟩

def Shape.resetCells (q : Shape) (x n : Nat) :=
  q.outerCells x (n+1) ++ [scalar n,scalar n,scalar q.m]

theorem reset_width : (q.resetCells x n).length = q.outerSlot+5 := by
  simp [Shape.resetCells,outer_width]

theorem down_model (lt : n < v) (lim : v < 2^64) (val : ρ.ints u = ↑(n+1))
    (a : ρ.ints (u+2) = ↑n) (b : ρ.ints (u+3) = ↑n) : Holds ρ (down u) := by
  rw [down_iff,a,b,val]
  have small := fit (Nat.lt_trans lt lim)
  exact ⟨⟨by omega,small⟩,rfl,small⟩

theorem reset_model (bound : q.Bounded) (small : x < 256) (lt : n < q.v)
    (h : Fills ρ 0 (q.resetCells x n)) :
    Holds ρ q.innerInit ∧ ρ.ints (q.outerSlot+3) = ↑n ∧ ρ.ints (q.outerSlot+4) = ↑q.m := by
  simp only [Shape.resetCells,fills_append,Nat.zero_add,outer_width,fills_cons,Cell.read,scalar] at h
  obtain ⟨out,⟨a,_⟩,⟨b,_⟩,⟨d,_⟩,_⟩ := h
  obtain ⟨start,val,m⟩ := outer_model bound small lt out
  simp only [Nat.succ_pos,decide_true] at start
  have step := down_model lt bound.2.2.2.1 val a b
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨start,step⟩,Cross.asNum_iff.mpr ?_⟩,b,d⟩
  change ρ.ints (q.outerSlot+4) = ρ.ints (q.sizes.length+2) ∧ Word 64 (ρ.ints (q.outerSlot+4))
  rw [m,show ρ.ints (q.outerSlot+4) = _ from d]
  exact ⟨rfl,fit bound.2.2.1⟩

end Makoto.S1.Grid
