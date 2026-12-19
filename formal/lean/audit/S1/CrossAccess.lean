import CrossFacts

/-! At each granted site, first establish the arithmetic rows in order.
Only then may the two nonempty and disjointness rows use the checked
aliases. This order matters when a proposed endpoint overflows. -/
namespace Makoto.S1.Cross
open Projection

set_option maxHeartbeats 1900000

def Shape.Room (q : Shape) (k : Int) :=
  0 < q.first ∧ q.first ≤ q.gap ∧ k + q.gap < q.hi ∧ q.hi ≤ q.n

def Block.Room (b : Block) (q : Shape) :=
  ∀ ρ, Holds ρ b.facts → (ρ.lists b.root).length = q.n ∧
    0 ≤ ρ.ints b.index ∧ q.Room (ρ.ints b.index)

def Slots (ρ : Env) (q : Shape) (a : Nat) (k : Int) :=
  ρ.ints a = k + q.first ∧ ρ.ints (a+1) = k ∧ ρ.ints (a+2) = k + q.first ∧
  ρ.ints (a+3) = k + q.gap ∧ ρ.ints (a+4) = k + q.gap ∧ ρ.ints (a+5) = ↑q.hi

variable {q : Shape} {b : Block} {ρ : Env} {r a : Nat} {x y : E .int}

theorem bounds_iff : Holds ρ (bounds r a x y) ↔
    (ρ.ints a = x.eval ρ 0 ∧ Word 64 (ρ.ints a)) ∧
    (ρ.ints (a+1) = y.eval ρ 0 ∧ Word 64 (ρ.ints (a+1))) ∧
    ρ.ints a ≤ ρ.ints (a+1) ∧ ρ.ints (a+1) ≤ (ρ.lists r).length := by
  simp only [bounds,holds_append,asNum_iff,holds_cons,holds_nil,and_true,and_assoc,E.eval,
    Makoto.Seq.len]

theorem required_iff (lo : 0 ≤ ρ.ints a) (hi : ρ.ints (a+1) ≤ (ρ.lists r).length) :
    (required r a).eval ρ 0 ↔ ρ.ints a < ρ.ints (a+1) := by
  change (0 : Int) < ↑(V2.list_slice (ρ.lists r) (ρ.ints a) (ρ.ints (a+1))).length ↔ _
  simp only [V2.list_slice,List.length_take,List.length_drop]
  omega

theorem apart_iff : (apart a).eval ρ 0 ↔
    ρ.ints (a+1) = ρ.ints (a+2) ∨ ρ.ints (a+4) = ρ.ints (a+5) ∨
    ρ.ints (a+2) ≤ ρ.ints (a+4) ∨ ρ.ints (a+5) ≤ ρ.ints (a+1) := by rfl

theorem Block.necessary (small : q.hi < 2^64) (valid : Valid (b.rows q)) (start : Holds ρ (b.start q.boxed))
    (len : (ρ.lists b.root).length = q.n) (pos : 0 ≤ ρ.ints b.index)
    (slots : Slots ρ q (b.offset q.boxed) (ρ.ints b.index)) :
    Holds ρ (b.locals q) ∧ q.Room (ρ.ints b.index) := by
  simp only [rows,valid_cons,valid_nil,and_true] at valid
  obtain ⟨sum₁,order₁,upper₁,sum₂,order₂,upper₂,sep,need₁,need₂⟩ := valid
  let a := b.offset q.boxed
  obtain ⟨u,v,w,x,y,z⟩ := slots
  have first : Holds ρ (asNum a (add b.index q.first)) := by
    refine asNum_iff.mpr ⟨u,?_⟩
    rw [show ρ.ints a = _ from u]
    exact (word_iff ρ 64 (add b.index q.first)).mp (sum₁ ρ start)
  have one := holds_append.mpr ⟨start,first⟩
  have ord : ρ.ints b.index ≤ ρ.ints a := order₁ ρ one
  have hi : ρ.ints a ≤ (ρ.lists b.root).length := upper₁ ρ one
  have checked : Holds ρ (firstRange b a) := by
    refine bounds_iff.mpr ⟨⟨v,?_⟩,⟨?_,?_⟩,?_,?_⟩
    all_goals
      have fit := (asNum_iff.mp first).2
      simp only [E.eval,Word,a,Nat.add_assoc,Nat.reduceAdd] at *
      omega
  have both := holds_append.mpr ⟨one,checked⟩
  have next : Holds ρ (asNum (a+3) (add b.index q.gap)) := by
    refine asNum_iff.mpr ⟨x,?_⟩
    rw [show ρ.ints (a+3) = _ from x]
    exact (word_iff ρ 64 (add b.index q.gap)).mp (sum₂ ρ both)
  have three := holds_append.mpr ⟨both,next⟩
  have bound : ρ.ints (a+3) ≤ q.hi := order₂ ρ three
  have endBound : (q.hi : Int) ≤ (ρ.lists b.root).length := upper₂ ρ three
  have last : Holds ρ (secondRange b a q.hi) := by
    refine bounds_iff.mpr ⟨⟨?_,?_⟩,⟨z,?_⟩,?_,?_⟩
    all_goals
      have fit := (asNum_iff.mp next).2
      simp only [E.eval,Word,a,Nat.add_assoc,Nat.reduceAdd] at *
      omega
  have locals : Holds ρ (b.locals q) :=
    holds_append.mpr ⟨holds_append.mpr ⟨holds_append.mpr ⟨first,checked⟩,next⟩,last⟩
  have all := holds_append.mpr ⟨start,locals⟩
  have dis := (apart_iff (ρ := ρ) (a := a)).mp (sep ρ all)
  have nz₁ := (required_iff (ρ := ρ) (r := b.root) (a := a+1)
    (by unfold a; omega) (by simp only [a,Nat.add_assoc,Nat.reduceAdd] at *; omega)).mp (need₁ ρ all)
  have nz₂ := (required_iff (ρ := ρ) (r := b.root) (a := a+4)
    (by unfold a; omega) (by simp only [a,Nat.add_assoc,Nat.reduceAdd] at *; omega)).mp (need₂ ρ all)
  refine ⟨locals,?_⟩
  unfold Shape.Room
  simp only [a,Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem Block.sufficient (bound : q.Bounded) (safe : b.Room q) : Valid (b.rows q) := by
  have small := bound.1
  simp only [rows,valid_cons,valid_nil,and_true,Row.valid,row]
  repeat' apply And.intro
  all_goals
    intro τ facts
    have source : Holds τ b.facts := by
      simp only [start,holds_append] at facts
      grind
    obtain ⟨size,lo,first,gap,hi,last⟩ := safe τ source
    simp only [locals,firstRange,secondRange,holds_append,bounds_iff,asNum_iff,
      word_iff,add,apart_iff,E.eval,Kind.denote,Nat.add_assoc,Nat.reduceAdd,Makoto.Seq.len,Word] at facts ⊢
    try apply required_iff _ _ |>.mpr
    all_goals try simp only [Nat.add_assoc,Nat.reduceAdd]
    all_goals omega

end Makoto.S1.Cross
