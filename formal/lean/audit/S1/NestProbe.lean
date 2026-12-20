import NestReach
import GridProbe

/-! Select a branch using two actual current array values. Even for
the second read, first establish the overflow and bounds rows that
precede its result. No facts about unread bytes are assumed. -/
namespace Makoto.S1.Nest
open Projection
open Grid (Point paint_get)
open Multi (Cell Fills fills_append fills_cons scalar bit)

variable {s : Scope} {q : Shape} {a : Load} {f : Color} {ρ : Env}
  {k u r t site : Nat} {vs : Cross.Vars} {hs : Cross.Facts} {b : Bool}

def Load.cells (a : Load) (f : Color) (k u : Nat) :=
  let i := a.index.atPoint k u
  [scalar i,scalar i,scalar (f a.root)]

theorem Load.realize (bound : a.Bounded q.sizes.length) (fixed : Fixed q s k u f ρ)
    (small : ∀ i, f i < 256) (valid : Valid (a.rows s r site t vs hs)) (pre : Holds ρ hs)
    (h : Fills ρ r (a.cells f k u)) :
    a.Fits q.sizes k u ∧ Holds ρ (a.facts s r) ∧ ρ.ints (r+2) = ↑(f a.root) := by
  simp only [cells,fills_cons,Cell.read,scalar] at h
  obtain ⟨⟨idx,_⟩,⟨alias,_⟩,⟨byte,_⟩,_⟩ := h
  simp only [rows,valid_cons,valid_nil,and_true] at valid
  have ok := (word_iff _ _ (a.index.term s.last s.sum)).mp (valid.1 ρ pre)
  rw [Grid.Index.eval_term _ fixed.pt] at ok
  have sum : Holds ρ (Cross.asNum r (a.index.term s.last s.sum)) := by
    rw [Cross.asNum_iff,idx,Grid.Index.eval_term _ fixed.pt]
    exact ⟨rfl,ok⟩
  have lt : ρ.ints r < (ρ.lists (s.root a.root)).length :=
    valid.2 ρ (holds_append.mpr ⟨pre,sum⟩)
  have root := fixed.current _ bound.1
  rw [idx,root,Grid.paint,List.length_replicate] at lt
  have inside := Int.ofNat_lt.mp lt
  refine ⟨inside,holds_append.mpr ⟨holds_append.mpr ⟨sum,Cross.asNum_iff.mpr ?_⟩,?_⟩,byte⟩
  · change ρ.ints (r+1) = ρ.ints r ∧ Word 64 (ρ.ints (r+1))
    rw [alias,idx]
    exact ⟨rfl,ok⟩
  simp only [holds_cons,holds_nil,and_true,Load.bound,word_iff,E.eval,alias,
    show ρ.ints (r+2) = _ from byte,root,paint_get inside]
  have tiny := small a.root
  exact ⟨by simpa only [Makoto.Seq.len,Grid.paint,List.length_replicate] using lt,
    True.intro,by unfold Word; omega⟩

-- At a join the declaration order may differ from the local RHS.
-- The established bound suffices to rebuild the read in its shifted slot.
theorem Load.rebind (bound : a.Bounded q.sizes.length) (fixed : Fixed q s k u f ρ)
    (small : ∀ i, f i < 256) (fits : a.Fits q.sizes k u)
    (tiny : ∀ i ∈ q.sizes, i ≤ 65535) (h : Fills ρ r (a.cells f k u)) :
    Holds ρ (a.facts s r) ∧ ρ.ints (r+2) = ↑(f a.root) := by
  have idx := Forest.array_size_bound tiny bound.1
  unfold Fits at fits
  have ok := Multi.fit (k := a.index.atPoint k u) (by omega)
  simp only [cells,fills_cons,Cell.read,scalar] at h
  obtain ⟨⟨i,_⟩,⟨j,_⟩,⟨byte,_⟩,_⟩ := h
  refine ⟨holds_append.mpr ⟨holds_append.mpr
    ⟨Cross.asNum_iff.mpr ?_,Cross.asNum_iff.mpr ?_⟩,?_⟩,byte⟩
  · rw [i,Grid.Index.eval_term _ fixed.pt]
    exact ⟨rfl,ok⟩
  · change ρ.ints (r+1) = ρ.ints r ∧ Word 64 (ρ.ints (r+1))
    rw [j,i]
    exact ⟨rfl,ok⟩
  simp only [holds_cons,holds_nil,and_true,Load.bound,word_iff,E.eval,j,
    show ρ.ints (r+2) = _ from byte,fixed.current _ bound.1,paint_get fits]
  have size := small a.root
  exact ⟨by simp [Makoto.Seq.len,Grid.paint,fits],True.intro,by unfold Word; omega⟩

def mark (a b : Load) (gt want : Bool) (i : Nat) : Nat :=
  if want && i == (if gt then a.root else b.root) then 1 else 0

-- Exercise the longer path for each requested outcome. The four
-- roots can be assigned independently. Equal bytes force a false test.
def Shape.firstBit (q : Shape) (b : Bool) := match q.extra with
  | none => b
  | some e => !e.either

def Shape.color (q : Shape) (b : Bool) (i : Nat) : Nat :=
  let primary := mark q.left q.right q.gt (q.firstBit b) i
  match q.extra with
  | none => primary
  | some e => if i = q.left.root ∨ i = q.right.root then primary else mark e.left e.right e.gt b i

theorem mark_small (a c : Load) (gt b : Bool) (i : Nat) : mark a c gt b i < 256 := by
  unfold mark
  split <;> split <;> decide

theorem Shape.color_byte (q : Shape) (b : Bool) (i : Nat) : q.color b i < 256 := by
  unfold color
  split
  · exact mark_small ..
  split <;> exact mark_small ..

theorem compare_ok {a c : Load} {gt : Bool} (different : a.root ≠ c.root)
    (x : ρ.ints (r+2) = ↑(mark a c gt b a.root))
    (y : ρ.ints (r+5) = ↑(mark a c gt b c.root))
    (flag : ρ.flags (r+6) = b) :
    (compareFact gt r).eval ρ 0 := by
  cases gt <;> cases b <;>
    simp [compareFact,E.eval,flag,x,y,mark,different,Ne.symm different]

def firstCells (q : Shape) (b : Bool) (k u : Nat) :=
  q.left.cells (q.color b) k u ++ q.right.cells (q.color b) k u ++ [bit (q.firstBit b)]

theorem first_model (bound : q.Bounded) (fixed : Fixed q s k u (q.color b) ρ)
    (valid : Valid (s.firstRows q)) (h : Fills ρ s.base (firstCells q b k u)) :
    q.left.Fits q.sizes k u ∧ q.right.Fits q.sizes k u ∧ Holds ρ (s.firstFacts q) ∧
    ρ.flags (s.base+6) = q.firstBit b := by
  obtain ⟨_,_,_,_,_,left,right,diff,_⟩ := bound
  obtain ⟨one,two⟩ := ArrayCall.valid_append.mp valid
  simp only [firstCells,fills_append] at h
  obtain ⟨⟨a,c⟩,bitCell⟩ := h
  obtain ⟨l,ok,x⟩ := Load.realize left fixed (q.color_byte b) one fixed.holds a
  have first := holds_append.mpr ⟨fixed.holds,ok⟩
  obtain ⟨r,ok',y⟩ := Load.realize right fixed (q.color_byte b) two first c
  have flag : ρ.flags (s.base+6) = q.firstBit b := (fills_cons.mp bitCell).1.2.1
  have cmp : (compareFact q.gt s.base).eval ρ 0 := by
    apply compare_ok diff _ _ flag
    · cases h : q.extra <;> simpa only [Shape.color,h,eq_self,or_true,true_or,if_true] using x
    · cases h : q.extra <;> simpa only [Shape.color,h,eq_self,or_true,true_or,if_true] using y
  exact ⟨l,r,holds_append.mpr
    ⟨holds_append.mpr ⟨first,ok'⟩,holds_cons.mpr ⟨cmp,holds_nil _⟩⟩,flag⟩

end Makoto.S1.Nest
