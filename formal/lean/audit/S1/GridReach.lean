import GridModels
import GridProbe

/-! A body valuation leaves arbitrary space for the chosen mixed call.
Use validity of the guard rows to justify the read, before introducing
the equality between the loaded byte and the guard's temporary. -/
namespace Makoto.S1.Grid
open Projection
open Multi (Cell Fills fills_cons fills_append scalar bit)
open Forest (size Lengths)
open Chain (pick)

variable {ρ : Env} {q : Shape} {n k x : Nat} {b : Bool}

def Shape.bodyCells (q : Shape) (x n k : Nat) :=
  q.resetCells x n ++ cutCells q.sizes q.cuts x (k+1) ++ [scalar k,scalar k]

theorem body_width : (q.bodyCells x n k).length = q.innerSlot+4 := by
  simp [Shape.bodyCells,reset_width,cutCells,palette,Shape.innerSlot,Nat.add_assoc]

theorem body_model (bound : q.Bounded) (small : x < 256) (hn : n < q.v) (hk : k < q.w)
    (h : Fills ρ 0 (q.bodyCells x n k)) :
    Holds ρ q.body ∧ Point ρ (q.outerSlot+3) (q.innerSlot+3) n k ∧
    ρ.ints (q.sizes.length+1) = 0 ∧
    ∀ i, i < q.sizes.length → ρ.lists (q.startCursor.root i) = paint x (size q.sizes i) := by
  have width : (cutCells q.sizes q.cuts x (k+1)).length = q.cuts.length+2 := by
    simp [cutCells,palette]
  rw [Shape.bodyCells,fills_append,fills_append,Nat.zero_add,reset_width,Nat.zero_add,
    List.length_append,reset_width,width,← Nat.add_assoc,← Shape.innerSlot] at h
  obtain ⟨⟨a,d⟩,step⟩ := h
  obtain ⟨init,idx,_⟩ := reset_model bound small hn a
  obtain ⟨cut,count,val⟩ := counter_model small hk bound.2.2.2.2.1 d
  simp only [Nat.succ_pos,decide_true] at count
  obtain ⟨lo,hi,_⟩ := (fills_cons.trans (and_congr_right fun _ => fills_cons)).mp step
  have dec := down_model hk bound.2.2.2.2.1 val lo.1 hi.1
  obtain ⟨_,_,zero,_,all⟩ := first_model bound small
    (fills_append.mp (fills_append.mp a).1).1
  refine ⟨holds_append.mpr ⟨holds_append.mpr
    ⟨holds_append.mpr ⟨init,cutFacts_iff.mpr cut⟩,count⟩,dec⟩,⟨idx,hi.1⟩,zero,?_⟩
  intro i bound
  simp only [Shape.startCursor,rootAt]
  split
  · exact painted (fills_append.mp d).1 (by assumption)
  exact all i bound

def GuardValid (q : Shape) :=
  ∀ ρ, Holds ρ q.body → (word 64 q.guardSum).eval ρ 0 ∧
    (Holds ρ (Cross.asNum (q.innerSlot+4) q.guardSum) →
      (q.guardBound (q.innerSlot+4)).eval ρ 0)

theorem guard_valid (valid : Valid q.control) : GuardValid q := by
  simp only [Shape.control,valid_cons,valid_nil,and_true] at valid
  obtain ⟨_,_,_,_,_,_,_,_,a,d⟩ := valid
  exact fun ρ h => ⟨a ρ h,fun p => d ρ (holds_append.mpr ⟨h,p⟩)⟩

def guardCells (index x : Nat) (b : Bool) := [scalar index,scalar index,scalar x,bit b]

theorem guard_model (bound : q.Bounded) (small : x < 256) (hn : n < q.v) (hk : k < q.w)
    (valid : GuardValid q) (flag : decide (x < q.threshold) = b)
    (h : Fills ρ 0 (q.bodyCells x n k))
    (cells : Fills ρ (q.innerSlot+4) (guardCells (q.index.atPoint n k) x b)) :
    q.index.atPoint n k < size q.sizes q.root ∧ Holds ρ (q.arm b) ∧
      Point ρ (q.outerSlot+3) (q.innerSlot+3) n k ∧ ρ.ints (q.sizes.length+1) = 0 ∧
      Lengths ρ q.sizes q.startCursor.root := by
  obtain ⟨body,pt,zero,all⟩ := body_model bound small hn hk h
  have root := all q.root bound.2.2.2.2.2.1
  have term : q.guardSum.eval ρ 0 = ↑(q.index.atPoint n k) := q.index.eval_term pt
  simp only [guardCells,fills_cons,Cell.read,scalar,bit] at cells
  obtain ⟨⟨a,_⟩,⟨d,_⟩,⟨e,_⟩,⟨_,f,_⟩,_⟩ := cells
  obtain ⟨wordOk,read⟩ := valid ρ body
  rw [word_iff,term] at wordOk
  have sum : Holds ρ (Cross.asNum (q.innerSlot+4) q.guardSum) := by
    rw [Cross.asNum_iff,a,term]
    exact ⟨rfl,wordOk⟩
  have le : ρ.ints (q.innerSlot+4) < (ρ.lists (q.startCursor.root q.root)).length := read sum
  rw [a,root,paint,List.length_replicate] at le
  have idx := Int.ofNat_lt.mp le
  refine ⟨idx,holds_append.mpr ⟨holds_append.mpr ⟨body,?_⟩,?_⟩,pt,zero,?_⟩
  · refine holds_append.mpr ⟨holds_append.mpr ⟨sum,Cross.asNum_iff.mpr ?_⟩,?_⟩
    · change ρ.ints (q.innerSlot+5) = ρ.ints (q.innerSlot+4) ∧ Word 64 (ρ.ints (q.innerSlot+5))
      rw [show ρ.ints (q.innerSlot+5) = _ from d,a]
      exact ⟨rfl,wordOk⟩
    simp only [holds_cons,holds_nil,and_true,Shape.guardBound,Multi.guardFact,word_iff,E.eval,
      show ρ.ints (q.innerSlot+5) = _ from d,show ρ.ints (q.innerSlot+6) = _ from e,
      show ρ.flags (q.innerSlot+7) = _ from f,root,paint_get idx]
    exact ⟨by simpa only [Makoto.Seq.len,paint,List.length_replicate] using le,
      True.intro,by unfold Word; omega,by simp [flag]⟩
  · exact holds_cons.mpr ⟨f,holds_nil _⟩
  intro i hi
  rw [all i hi,paint,List.length_replicate]

end Makoto.S1.Grid
