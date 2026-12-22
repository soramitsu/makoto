import InterleaveSufficient
import GridModels

/-! For the converse direction, use maximal inputs. At a loop entry
we copy the corresponding input. At its cut we may instead choose any
admissible counter, independently of the path taken before the cut.
A failed allocation preserves every root and allows a later probe. -/
namespace Makoto.S1.Interleave
open Projection
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Forest (Cursor Piece Zero)
open Chain (pick)

structure Inputs (q : Shape) (ρ : Env) : Prop where
  i : ρ.ints q.sizes.length = ↑q.l
  x : ρ.ints (q.sizes.length+1) = 0
  j : ρ.ints (q.sizes.length+2) = ↑q.m
  scale : ρ.ints (q.sizes.length+3) = ↑q.maxScale

def Reach (q : Shape) (s : Cursor) (i k : Nat) (hs : Cross.Facts) :=
  ∀ xs : List Cell, ∃ ρ, Fills ρ s.base xs ∧ Inputs q ρ ∧ ρ.ints i = ↑k ∧
    Zero ρ q.sizes s.root ∧ ∀ u ≥ s.base, Holds (pick ρ u) hs

variable {q : Shape} {s : Cursor} {i k d v n : Nat} {b : Bool} {p : Piece}
  {hs : Cross.Facts} {a : Cut} {ρ : Env}

theorem first_reach (bound : q.Bounded) :
    Reach q (startCursor q.sizes.length) q.sizes.length q.l q.entry := by
  intro ys
  let xs := Forest.rootsOf q.sizes ++ [scalar q.l,scalar 0,scalar q.m,scalar q.maxScale]
  let τ := Multi.envOf (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp (Multi.full (xs ++ ys))
  rw [show xs.length = q.sizes.length+4 by simp [xs,Forest.roots_length],Nat.zero_add] at r
  simp only [xs,fills_append,Forest.roots_length,Nat.zero_add,fills_cons] at l
  obtain ⟨arr,⟨lo,_⟩,⟨x,_⟩,⟨hi,_⟩,⟨f,_⟩,_⟩ := l
  have inputs : Inputs q τ := ⟨lo,x,hi,f⟩
  refine ⟨τ,r,inputs,lo,Forest.roots_zero arr,?_⟩
  intro u _
  apply entry_iff.mpr
  refine ⟨(Forest.roots_at arr).arrays,?_⟩
  simp only [pick,inputs.i,inputs.x,inputs.j,inputs.scale]
  exact ⟨fit bound.2.1,by unfold Word; decide,fit bound.2.2.1,fit bound.2.2.2.1,
    Int.le_refl _,Int.le_refl _,Int.le_refl _⟩

theorem Reach.after (pre : Reach q s i k hs) (skip : Forest.CanSkip q.sizes i k s p) :
    Reach q p.next i k (hs ++ p.facts) := by
  obtain ⟨xs,width,tr⟩ := skip
  intro ys
  obtain ⟨τ,lay,inputs,idx,zero,ready⟩ := pre (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  refine ⟨τ,r,inputs,idx,(tr τ p.next.base (Nat.le_refl _) idx zero l).2,?_⟩
  intro u later
  exact holds_append.mpr ⟨ready u (by omega),(tr τ u later idx zero l).1⟩

theorem Inputs.seed_eq (inputs : Inputs q ρ) (flag : Bool) :
    ρ.ints (seed flag q.sizes.length (q.sizes.length+2)) = ↑(seed flag q.l q.m) := by
  cases flag
  · exact inputs.i
  · exact inputs.j

theorem seed_small (bound : q.Bounded) (flag : Bool) : seed flag q.l q.m < 2^64 := by
  cases flag
  · exact bound.2.1
  · exact bound.2.2.1

theorem Cut.init_ok (eq : a.ns = q.sizes) (bound : q.Bounded)
    (inputs : Inputs q ρ) (val : ρ.ints a.s.base = ↑(seed a.second q.l q.m)) (u : Nat) :
    Holds (pick ρ u) a.init := by
  apply Cross.asNum_iff.mpr
  change ρ.ints a.s.base = ρ.ints (seed a.second a.ns.length (a.ns.length+2)) ∧
    Word 64 (ρ.ints a.s.base)
  rw [eq,val,inputs.seed_eq]
  exact ⟨rfl,fit (seed_small bound a.second)⟩

def Cut.afterCut (a : Cut) : Cursor := {a.inside with base := a.r+2}

-- Keep the parent index in the same valuation as the arbitrary loop
-- counter. The maximal sum must be witnessed at one simultaneous cut.
def PairReach (q : Shape) (s : Cursor) (i k j n : Nat) (hs : Cross.Facts) :=
  ∀ xs : List Cell, ∃ ρ, Fills ρ s.base xs ∧ Inputs q ρ ∧ ρ.ints i = ↑k ∧
    ρ.ints j = ↑n ∧ Zero ρ q.sizes s.root ∧ ∀ u ≥ s.base, Holds (pick ρ u) hs

theorem PairReach.left {j : Nat} (r : PairReach q s i k j n hs) : Reach q s i k hs := by
  intro ys
  obtain ⟨τ,lay,inputs,idx,_,zero,ready⟩ := r ys
  exact ⟨τ,lay,inputs,idx,zero,ready⟩

theorem Reach.cut (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Reach q a.s i k hs) (le : n ≤ a.cap) (lim : a.cap < 2^64) :
    PairReach q a.afterCut i k a.r n (hs ++ a.cut (decide (n > 0))) := by
  intro ys
  let xs := Grid.cutCells a.ns a.js 0 n
  obtain ⟨τ,lay,inputs,idx,zero,ready⟩ :=
    pre (scalar (seed a.second q.l q.m) :: (xs ++ ys))
  obtain ⟨val,more⟩ := fills_cons.mp lay
  obtain ⟨cells,out⟩ := fills_append.mp more
  rw [show xs.length = a.js.length + 2 by simp [xs,Grid.cutCells,Grid.palette],
    ← Nat.add_assoc] at out
  obtain ⟨arr,ct,nval⟩ := Grid.counter_model (by decide : 0 < 256) le lim cells
  refine ⟨τ,out,inputs,idx,nval,?_,?_⟩
  · intro j hj
    change τ.lists (a.root j) = _
    unfold Cut.root
    split
    · rename_i mem
      rw [← eq]
      exact Grid.painted (fills_append.mp cells).1 mem
    exact zero j hj
  · intro u later
    change a.r+2 ≤ u at later
    unfold Cut.r at later
    refine holds_append.mpr ⟨ready u (by omega),holds_append.mpr ⟨holds_append.mpr
      ⟨a.init_ok eq bound inputs val.1 u,Grid.cutFacts_iff.mpr arr⟩,?_⟩⟩
    exact Grid.counter_iff.mpr ((Grid.counter_iff (ρ := τ)).mp ct)

def Cut.afterSub (a : Cut) : Cursor := {a.inside with base := a.r+4}

theorem Reach.sub (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Reach q a.s i k hs) (lt : n < a.cap) (lim : a.cap < 2^64) :
    PairReach q a.afterSub i k (a.r+3) n (hs ++ a.sub) := by
  have cut := pre.cut eq bound (n := n+1) lt lim
  intro ys
  obtain ⟨τ,lay,inputs,parent,idx,zero,ready⟩ := cut (scalar n :: scalar n :: ys)
  obtain ⟨first,next⟩ := fills_cons.mp lay
  obtain ⟨last,out⟩ := fills_cons.mp next
  have step := Grid.down_model (ρ := τ) (u := a.r) lt lim idx first.1 last.1
  refine ⟨τ,out,inputs,parent,last.1,zero,?_⟩
  intro u later
  change a.r+4 ≤ u at later
  obtain ⟨h,facts⟩ := holds_append.mp (ready u (show a.r+2 ≤ u by omega))
  exact holds_append.mpr ⟨h,holds_append.mpr ⟨facts,Grid.down_iff.mpr
    ((Grid.down_iff (ρ := τ)).mp step)⟩⟩

theorem product_eq (eq : a.ns = q.sizes) (inputs : Inputs q ρ)
    (idx : ρ.ints (a.r+3) = ↑n) (u : Nat) :
    a.product.eval (pick ρ u) 0 = ↑(n*q.maxScale) := by
  change ρ.ints (a.r+3) * ρ.ints (a.ns.length+3) = _
  rw [eq,idx,inputs.scale,Int.natCast_mul]

def Cut.afterMul (a : Cut) : Cursor := {a.inside with base := a.r+5}

theorem PairReach.scale (eq : a.ns = q.sizes)
    (pre : PairReach q a.afterSub i k (a.r+3) n (hs ++ a.sub))
    (small : n*q.maxScale < 2^64) :
    PairReach q a.afterMul i k (a.r+4) (n*q.maxScale) (hs ++ a.scaled) := by
  intro ys
  obtain ⟨τ,lay,inputs,parent,idx,zero,ready⟩ := pre (scalar (n*q.maxScale) :: ys)
  obtain ⟨val,out⟩ := fills_cons.mp lay
  have scaled : τ.ints (a.r+4) = ↑(n*q.maxScale) := val.1
  refine ⟨τ,out,inputs,parent,scaled,zero,?_⟩
  intro u later
  change a.r+5 ≤ u at later
  obtain ⟨h,facts⟩ := holds_append.mp (ready u (show a.r+4 ≤ u by omega))
  refine holds_append.mpr ⟨h,holds_append.mpr ⟨facts,Cross.asNum_iff.mpr ?_⟩⟩
  rw [product_eq eq inputs idx]
  exact ⟨scaled,show Word 64 (τ.ints (a.r+4)) by rw [scaled]; exact fit small⟩

theorem Reach.body (pre : PairReach q a.afterMul a.parent k (a.r+4) n (hs ++ a.scaled))
    (small : indexOf a.acc k n < 2^64) :
    Reach q a.inside a.key (indexOf a.acc k n) (hs ++ a.body) := by
  intro ys
  cases acc : a.acc with
  | false =>
    obtain ⟨τ,lay,inputs,_,idx,zero,ready⟩ := pre ys
    rw [Cut.body,acc,if_neg Bool.false_ne_true,Cut.key,acc]
    have base : a.inside.base = a.r+5 := by simp [Cut.inside,acc]
    refine ⟨τ,?_,inputs,idx,zero,?_⟩
    · rw [base]; exact lay
    rw [base]; exact ready
  | true =>
    obtain ⟨τ,lay,inputs,parent,idx,zero,ready⟩ := pre (scalar (k+n) :: ys)
    obtain ⟨h,out⟩ := fills_cons.mp lay
    have val : τ.ints (a.r+5) = ↑(k+n) := h.1
    have base : a.inside.base = a.r+6 := by simp [Cut.inside,acc,Nat.add_assoc]
    rw [Cut.body,acc,if_pos rfl,Cut.key,acc]
    rw [acc] at small
    refine ⟨τ,?_,inputs,val,zero,?_⟩
    · rw [base]; exact out
    intro u later
    rw [base] at later
    obtain ⟨prior,facts⟩ := holds_append.mp (ready u (show a.r+5 ≤ u by omega))
    refine holds_append.mpr ⟨prior,holds_append.mpr ⟨facts,Cross.asNum_iff.mpr ?_⟩⟩
    change τ.ints (a.r+5) = τ.ints a.parent + τ.ints (a.r+4) ∧ Word 64 (τ.ints (a.r+5))
    rw [val,parent,idx,← Int.natCast_add]
    exact ⟨rfl,fit small⟩

end Makoto.S1.Interleave
