import NestCuts
import GridModels

/-! Construct valuations with prescribed bytes on every root. The
initial and latest binders may share a slot for a read-only array.
A suffix of fresh cells remains available for the next level. -/
namespace Makoto.S1.Nest
open Projection
open Multi (Cell Fills fills_append fills_cons scalar bit envOf full fit)
open Grid (paint paint_ok)
open Forest (size Lengths)

abbrev Color := Nat → Nat

def Paints (ρ : Env) (ns : List Nat) (f : Color) (rs : Nat → Nat) :=
  ∀ i, i < ns.length → ρ.lists (rs i) = paint (f i) (size ns i)

def palette (ns js : List Nat) (f : Color) : List Cell :=
  js.map fun i => {bytes := paint (f i) (size ns i)}

structure Fixed (q : Shape) (s : Scope) (k u : Nat) (f : Color) (ρ : Env) : Prop where
  holds : Holds ρ s.hs
  pt : Grid.Point ρ s.last s.sum k u
  i : ρ.ints q.sizes.length = ↑q.l
  j : ρ.ints (q.sizes.length+2) = ↑q.m
  x : ρ.ints (q.sizes.length+1) = 0
  entry : Paints ρ q.sizes f id
  current : Paints ρ q.sizes f s.root

def Reach (q : Shape) (s : Scope) (k u : Nat) :=
  ∀ f : Color, (∀ i, f i < 256) → ∃ xs : List Cell, xs.length = s.base ∧
    ∀ ρ, Fills ρ 0 xs → Fixed q s k u f ρ

variable {q : Shape} {s : Scope} {ρ : Env} {ns js : List Nat} {d : Layer}
  {f : Color} {i k u r n : Nat} {rs : Nat → Nat}

theorem Paints.lengths (h : Paints ρ ns f rs) : Lengths ρ ns rs := by
  intro i hi
  rw [h i hi,paint,List.length_replicate]

theorem Paints.arrays (h : Paints ρ ns f id) (small : ∀ j, f j < 256) :
    Forest.Arrays ρ ns 0 := by
  intro j hj
  rw [Nat.zero_add,show ρ.lists j = _ from h j hj]
  exact paint_ok (small _)

theorem painted (h : Fills ρ r (palette ns js f)) (mem : i ∈ js) :
    ρ.lists (r + js.idxOf i) = paint (f i) (size ns i) := by
  have atI : js[js.idxOf i]? = some i := by
    clear h
    induction js with
    | nil => contradiction
    | cons a as ih =>
      by_cases eq : i = a
      · simp [eq]
      · simp [List.idxOf_cons,show (a == i) = false by simp [Ne.symm eq],
          ih (by simpa [eq] using mem)]
  exact (h (js.idxOf i) {bytes := paint (f i) (size ns i)}
    (by simp only [palette,List.getElem?_map,atI]; rfl)).2.2

theorem first_reach (bound : q.Bounded) : Reach q q.initialScope 0 0 := by
  intro f small
  let n := q.sizes.length
  let xs := palette q.sizes (List.range n) f
  have width : xs.length = n := by simp [xs,palette]
  refine ⟨xs ++ [scalar q.l,scalar 0,scalar q.m,scalar 0],by simp [width,Shape.initialScope,n],?_⟩
  intro ρ h
  simp only [fills_append,Nat.zero_add,width,fills_cons,Cell.read,scalar] at h
  obtain ⟨a,⟨b,_⟩,⟨x,_⟩,⟨c,_⟩,⟨z,_⟩,_⟩ := h
  have all : Paints ρ q.sizes f id := by
    intro i lt
    simpa only [Nat.zero_add,id] using
      (a i {bytes := paint (f i) (size q.sizes i)} (by simp [xs,palette,n,lt])).2.2
  refine ⟨initial_iff.mpr ?_,⟨z,z⟩,b,c,x,all,all⟩
  unfold n at b x c z
  simp only [b,x,c,z]
  exact ⟨⟨all.arrays small,fit bound.2.1,by unfold Word; decide,fit bound.2.2.1,
    Int.le_refl _,Int.le_refl _⟩,by decide,by unfold Word; decide⟩

theorem Fixed.seed (a : Fixed q s k u f ρ) (bound : q.Bounded)
    (eq : ρ.ints s.base = ↑(d.seed q.l q.m)) : Holds ρ (s.initFacts q d) := by
  refine holds_append.mpr ⟨a.holds,Cross.asNum_iff.mpr ?_⟩
  rw [eq]
  cases b : d.second <;> simp [Layer.seed,b,E.eval,a.i,a.j]
  · exact fit bound.2.1
  exact fit bound.2.2.1

def cutCells (q : Shape) (d : Layer) (f : Color) (n : Nat) :=
  [scalar (d.seed q.l q.m)] ++ palette q.sizes q.cuts f ++ [scalar n,bit (decide (n > 0))]

theorem cut_width : s.base + (cutCells q d f n).length = s.slot q+2 := by
  simp [cutCells,palette,Scope.slot,Nat.add_assoc]
  omega

theorem Fixed.cut (a : Fixed q s k u f ρ) (bound : q.Bounded) (small : ∀ j, f j < 256)
    (cap : d.cap < 2^64) (le : n ≤ d.cap) (h : Fills ρ s.base (cutCells q d f n)) :
    Holds ρ (s.cut q d (decide (n > 0))) ∧ ρ.ints (s.slot q) = ↑n ∧
      Paints ρ q.sizes f (Grid.rootAt q.cuts (s.base+1)) := by
  rw [cutCells,fills_append,fills_append,List.length_append,show
    (palette q.sizes q.cuts f).length = q.cuts.length by simp [palette],List.length_singleton,
    ← Nat.add_assoc,← Scope.slot] at h
  obtain ⟨⟨one,arrays⟩,rest⟩ := h
  simp only [fills_cons,Cell.read,scalar,bit] at rest
  obtain ⟨⟨num,_⟩,⟨_,flag,_⟩,_⟩ := rest
  have init := a.seed (d := d) bound (fills_cons.mp one).1.1
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨init,Grid.cutFacts_iff.mpr ?_⟩,
    Grid.counter_iff.mpr ?_⟩,num,?_⟩
  · intro j mem
    rw [painted arrays mem]
    exact paint_ok (small j)
  · rw [num,flag]
    exact ⟨fit (Nat.lt_of_le_of_lt le cap),Int.ofNat_le.mpr le,by simp,rfl⟩
  intro j hj
  unfold Grid.rootAt
  split
  · exact painted arrays (by assumption)
  exact a.entry j hj

end Makoto.S1.Nest
