import BlendRelease
import GridModels

/-! A low or high probe takes one consistent assignment to all coefficient
slots, even if several loops use the same slot. Root contents can be
chosen separately at each byte. Future row binders remain unconstrained. -/
namespace Makoto.S1.Blend.Nested
open Projection
open Forest (Cursor size)
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Chain (pick)

def point (u : Band) (high : Bool) := if high then u.hi else u.lo
def start (q : Shape) (high : Bool) := point ⟨q.low,q.l⟩ high
def coeff (q : Shape) (high : Bool) (j : Nat) :=
  if high then (q.factor j).hi else (q.factor j).lo

structure Inputs (q : Shape) (high : Bool) (ρ : Env) : Prop where
  i : ρ.ints q.sizes.length = ↑(start q high)
  x : ρ.ints (q.sizes.length+1) = 0
  j : ρ.ints (q.sizes.length+2) = ↑q.m
  factors : ∀ f, f < q.factors.length → ρ.ints (q.sizes.length+3+f) = coeff q high f

abbrev Byte := {v : Int // Ty.u8.Fits v}
abbrev Paint := Nat → Nat → Byte

def image (f : Paint) (ns : List Nat) (j : Nat) : List Int :=
  (List.range (size ns j)).map (fun k => (f j k).val)

def cells (f : Paint) (ns js : List Nat) : List Cell :=
  js.map fun j => { bytes := image f ns j }

def Painted (ρ : Env) (f : Paint) (ns : List Nat) (rs : Nat → Nat) :=
  ∀ j, j < ns.length → ρ.lists (rs j) = image f ns j

def Agree (f : Paint) (k : Nat) (hist : List Test) :=
  ∀ p ∈ hist, decide ((f p.r (k+p.o)).val < ↑p.t) = p.side

variable {ρ : Env} {q : Shape} {high : Bool} {f : Paint} {ns js : List Nat} {s : Cursor}
  {r j k i o t : Nat} {hist : List Test} {side : Bool}

theorem image_get (idx : k < size ns j) :
    Makoto.Seq.get (image f ns j) (↑k) = (f j k).val := by
  simp [Makoto.Seq.get,image,List.getD,idx]

theorem image_ok : Projection.Array (size ns j) (image f ns j) := by
  refine ⟨by simp [image],?_⟩
  intro l lo hi
  simp only [image,List.length_map,List.length_range] at hi
  have eq := image_get (f := f) (ns := ns) (j := j) (k := l.toNat) (by omega)
  rw [Int.toNat_of_nonneg lo] at eq
  rw [eq]
  have ok : 0 ≤ (f j l.toNat).val ∧ (f j l.toNat).val ≤ 255 := (f j l.toNat).property
  unfold Word
  omega

theorem Painted.lengths (h : Painted ρ f ns s.root) : Forest.Lengths ρ ns s.root := by
  intro r hr
  rw [h r hr,image,List.length_map,List.length_range]

theorem cells_at (h : Fills ρ i (cells f ns js)) (mem : j ∈ js) :
    ρ.lists (i + js.idxOf j) = image f ns j := by
  have atJ : js[js.idxOf j]? = some j := by
    clear h
    induction js with
    | nil => contradiction
    | cons x xs ih =>
      by_cases e : x = j
      · simp [e]
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,
        ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]
  exact (h (js.idxOf j) {bytes := image f ns j}
    (by simp only [cells,List.getElem?_map,atJ]; rfl)).2.2

theorem Agree.keep (ag : Agree f k hist) (writes : Nat → Bool) :
    Agree f k (retain hist writes) :=
  fun p hp => ag p (List.mem_filter.mp hp).1

theorem Agree.observe (ag : Agree f k hist)
    (eq : decide ((f r (k+o)).val < t) = side) :
    allows hist r o t side = true ∧ Agree f k (⟨r,o,t,side⟩::hist) := by
  refine ⟨allows_of ?_ eq,?_⟩
  · intro p hp root off
    simpa [root,off] using ag p hp
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · exact eq
  exact ag p h

theorem Agree.set (ag : Agree f k hist) (lo : 0 < t) (hi : t < 256)
    (ok : allows hist r o t side = true) :
    ∃ g, Agree g k (⟨r,o,t,side⟩::hist) ∧
      ∀ j m, ¬(j = r ∧ m = k+o) → g j m = f j m := by
  have has : Agrees hist r o (f r (k+o)).val := by
    refine ⟨(f r (k+o)).property,?_⟩
    intro p hp root off
    simpa [root,off] using ag p hp
  obtain ⟨v,⟨fitV,old⟩,choose⟩ := (allows_iff ⟨_,has⟩ lo hi).mp ok
  let g : Paint := fun j i => if j = r ∧ i = k+o then ⟨v,fitV⟩ else f j i
  refine ⟨g,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · simpa [g] using choose
    unfold g
    split
    · rename_i same
      exact old p h same.1 (Nat.add_left_cancel same.2)
    exact ag p h
  intro j m ne
  simp [g,ne]

theorem coeff_ok (b : q.Bounded) : q.Input (coeff q high) := by
  intro j hj
  have h := Shape.factor_ordered b hj
  cases high
  · exact ⟨h.1,Int.le_refl _,h.2.2⟩
  exact ⟨h.2.1,h.2.2,Int.le_refl _⟩

theorem start_ok (b : q.Bounded) : q.low ≤ start q high ∧ start q high ≤ q.l := by
  cases high
  · exact ⟨Nat.le_refl _,b.2.2.2.1⟩
  exact ⟨b.2.2.2.1,Nat.le_refl _⟩

theorem entry (bound : q.Bounded) (inp : Inputs q high ρ) (roots : Painted ρ f q.sizes id)
    (u : Nat) : Holds (pick ρ u) q.entry := by
  let n := q.sizes.length
  obtain ⟨low,up⟩ := start_ok (high := high) bound
  have input := coeff_ok (high := high) bound
  simp only [Shape.entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,
    word_iff,Cross.less,E.eval,and_true,pick,inp.i,inp.j,inp.x]
  refine ⟨⟨⟨⟨?_,fit (Nat.lt_of_le_of_lt up bound.2.1),?_,fit bound.2.2.1⟩,?_⟩,
    Int.ofNat_le.mpr low,Int.ofNat_le.mpr up,Int.le_refl _⟩,?_⟩
  · intro r hr
    change Projection.Array _ (ρ.lists (0+r))
    rw [Nat.zero_add,show ρ.lists r = _ from roots r hr]
    exact image_ok
  · unfold Word; decide
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have lt := List.mem_range.mp hr
    apply SignedSlice.signed_iff.mpr
    change SignedScale.Word (ρ.ints (n+3+r))
    rw [inp.factors r lt]
    exact (input _ lt).1
  intro t ht
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
  have lt := List.mem_range.mp hr
  have b : Holds (pick ρ u) (SignedSlice.bounds (q.factor r) (n+3+r)) := by
    simp only [n,SignedSlice.bounds,holds_cons,holds_nil,and_true,E.eval,
      SignedSlice.eval_literal,pick,inp.factors r lt]
    exact (input _ lt).2
  exact b t ht

end Makoto.S1.Blend.Nested
