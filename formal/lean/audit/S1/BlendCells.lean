import BlendPath
import BlendFacts

/-! Address comparisons survive changes to unrelated cells. The
write arm may return arbitrary bytes of the specified length. The
refusal arm needs no facts about endpoints or returned bytes. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Cursor)

theorem splice_get {α : Type} [Inhabited α] {xs ys : List α} {lo hi j : Int} (start : 0 ≤ lo)
    (order : lo ≤ hi) (stop : hi ≤ xs.length) (width : (ys.length : Int) = hi-lo)
    (off : j < lo ∨ hi ≤ j) :
    Makoto.Seq.get (V2.list_splice xs lo hi ys) j = Makoto.Seq.get xs j := by
  by_cases nonneg : 0 ≤ j
  · simp only [Makoto.Seq.get,if_pos nonneg,List.getD_eq_getElem?_getD,V2.list_splice]
    rw [(splice_frame (xs := xs) (ys := ys) (lo := lo.toNat) (hi := hi.toNat)
      (by omega) (by omega) (by omega)).2 j.toNat (by omega)]
  simp [Makoto.Seq.get,nonneg]

-- Semantic rule for the guarded write-back preparation. Neither
-- disjointness nor the range premises are assumed on the other arm.
theorem joined_get {α : Type} [Inhabited α] {G H : Prop}
    {old written reply merged : List α} {lo hi j : Int}
    (cases : G ∨ H) (put : G → written = V2.list_splice old lo hi reply)
    (grant : G → merged = written) (refuse : H → merged = old)
    (window : G → 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ old.length ∧
      (reply.length : Int) = hi-lo ∧ (j < lo ∨ hi ≤ j)) :
    Makoto.Seq.get merged j = Makoto.Seq.get old j := by
  rcases cases with g | h
  · obtain ⟨pos,ord,lim,len,off⟩ := window g
    rw [grant g,put g]
    exact splice_get pos ord lim len off
  rw [refuse h]

variable {ρ : Env} {s : Cursor} {g : Forest.Call} {i n k r o t : Nat}
  {hist : List Test} {y : Bool}

def Cells (ρ : Env) (rs : Nat → Nat) (hist : List Test) :=
  ∀ p ∈ hist, decide (Makoto.Seq.get (ρ.lists (rs p.r)) p.o < p.t) = p.side

theorem Cells.after {rs next : Nat → Nat} {writes : Nat → Bool}
    (pre : Cells ρ rs hist) (off : ∀ j, writes j = false → next j = rs j) :
    Cells ρ next (retain hist writes) := by
  intro p hp
  obtain ⟨mem,skip⟩ := List.mem_filter.mp hp
  rw [off p.r (by simpa using skip)]
  exact pre p mem

theorem outside_iff {p : Test} {a : Forest.Arg} :
    outside k p a = true ↔ (p.r = a.root → p.o < k+a.lo ∨ k+a.hi ≤ p.o) := by
  by_cases h : p.r = a.root <;> simp [outside,h]

private theorem window {a : Forest.Arg} {p : Test} {u : Nat} {v : List Int}
    (idx : ρ.ints i = ↑k) (facts : Holds ρ (a.facts i r u))
    (len : (v.length : Int) = ρ.ints (u+3) - ρ.ints (u+2))
    (off : p.o < k+a.lo ∨ k+a.hi ≤ p.o) :
    0 ≤ ρ.ints (u+2) ∧ ρ.ints (u+2) ≤ ρ.ints (u+3) ∧
    ρ.ints (u+3) ≤ (ρ.lists r).length ∧
    (v.length : Int) = ρ.ints (u+3) - ρ.ints (u+2) ∧
    ((p.o : Int) < ρ.ints (u+2) ∨ ρ.ints (u+3) ≤ p.o) := by
  obtain ⟨initial,span⟩ := holds_append.mp facts
  obtain ⟨lo,hi⟩ := holds_append.mp initial
  obtain ⟨⟨l,pos⟩,⟨h,_⟩,ord,stop⟩ := Cross.bounds_iff.mp span
  have low := (Cross.asNum_iff.mp lo).1
  have high := (Cross.asNum_iff.mp hi).1
  simp only [E.eval,Cross.add,idx] at low high l h
  change ρ.ints (u+3) = ρ.ints (u+1) at h
  exact ⟨pos.1,ord,stop,len,by omega⟩

theorem Cells.call (prev : Cells ρ s.root hist) (idx : ρ.ints i = ↑k)
    (post : Holds ρ (s.after n i g)) : Cells ρ (s.step g).root (across hist k g) := by
  obtain ⟨⟨_,yes⟩,a,c⟩ := Forest.after_iff.mp post
  intro p hp
  obtain ⟨mem,skip⟩ := List.mem_filter.mp hp
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp skip
  have granted (ok : ρ.options (s.base+1) ≠ none) := by
    obtain ⟨before,after⟩ := holds_append.mp (yes ok)
    have ranges := (holds_append.mp before).2
    simp only [Cursor.ranges,holds_append] at ranges
    simp only [Cursor.restore,holds_cons,holds_nil,and_true] at after
    exact And.intro ranges after
  suffices get : Makoto.Seq.get (ρ.lists ((s.step g).root p.r)) p.o =
      Makoto.Seq.get (ρ.lists (s.root p.r)) p.o by rw [get]; exact prev p mem
  simp only [Cursor.step]
  split
  · rename_i root
    rw [root]
    refine joined_get (lo := ρ.ints (s.base+5)) (hi := ρ.ints (s.base+6)) (reply := ρ.lists (s.base+15)) (Classical.em _).symm ?_ a.1 a.2 ?_
    · intro ok
      exact (granted ok).2.2.2.2.2.2.2.1
    intro ok
    obtain ⟨⟨⟨rng,_⟩,_⟩,_,_,_,_,len,_⟩ := granted ok
    exact window (p := p) (v := ρ.lists (s.base+15)) idx rng len (outside_iff.mp left root)
  split
  · rename_i root
    rw [root]
    refine joined_get (lo := ρ.ints (s.base+13)) (hi := ρ.ints (s.base+14)) (reply := ρ.lists (s.base+16)) (Classical.em _).symm ?_ c.1 c.2 ?_
    · intro ok
      exact (granted ok).2.2.2.2.2.2.2.2
    intro ok
    obtain ⟨⟨_,rng⟩,_,_,_,_,_,len,_⟩ := granted ok
    exact window (p := p) (v := ρ.lists (s.base+16)) idx rng len (outside_iff.mp right root)
  rfl

theorem Cells.observe (prev : Cells ρ s.root hist) (idx : ρ.ints i = ↑k)
    (read : Holds ρ (load s i r o).facts)
    (choice : Holds ρ [Multi.guardFact (s.base+3) (s.base+2) t,Cross.test (s.base+3) y]) :
    allows hist r (k+o) t y = true ∧ Cells ρ s.root (⟨r,k+o,t,y⟩::hist) := by
  obtain ⟨_,current⟩ := Blend.observe (s := s) known_nil read choice
  have value := current _ List.mem_cons_self
  simp only [byte,idx] at value
  refine ⟨allows_of ?_ value,?_⟩
  · intro p hp root off
    simpa only [root,off,Int.natCast_add] using prev p hp
  intro p hp
  rcases List.mem_cons.mp hp with rfl | later
  · simpa only [Int.natCast_add] using value
  exact prev p later

end Makoto.S1.Blend
