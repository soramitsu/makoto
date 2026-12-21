import DispatchSkip

/-! A path fixes the colors of its active guard roots. A later sibling
can request any color after the join, including from the same root. -/
namespace Makoto.S1.Dispatch
open Projection
open Forest (Cursor Piece)
open Multi (Cell Fills fills_append fills_cons scalar fit)
open Chain (pick)
open Cross (Vars Facts)

def Reach (q : Shape) (f : Palette) (s : Cursor) (i k : Nat) (hs : Facts) :=
  ∀ xs : List Cell, ∃ ρ, Fills ρ s.base xs ∧ Inputs q ρ ∧ ρ.ints i = ↑k ∧
    Painted ρ f q.sizes s.root ∧ ∀ u ≥ s.base, Holds (pick ρ u) hs

def Flexible (q : Shape) (active : List Nat) (s : Cursor) (i k : Nat) (hs : Facts) :=
  ∀ request : Palette, ∃ f : Palette, (∀ r ∉ active, f r = request r) ∧ Reach q f s i k hs

variable {q : Shape} {s w : Cursor} {i k r o t n : Nat} {a : Cut} {p : Piece}
  {hs : Facts} {vs : Vars} {active : List Nat} {f : Palette}

theorem first_reach (bound : q.Bounded) :
    Flexible q [] (startCursor q.sizes.length) q.sizes.length q.l q.entry := by
  intro f
  refine ⟨f,fun _ _ => rfl,?_⟩
  intro ys
  let js := List.range q.sizes.length
  let xs := cells f q.sizes js ++ [scalar q.l,scalar 0,scalar q.m]
  let τ := Multi.envOf (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp (Multi.full (xs ++ ys))
  rw [show xs.length = q.sizes.length+3 by simp [xs,cells,js],Nat.zero_add] at r
  simp only [xs,fills_append,show (cells f q.sizes js).length = q.sizes.length by
    simp [cells,js],Nat.zero_add,fills_cons] at l
  obtain ⟨arr,⟨lo,_⟩,⟨x,_⟩,⟨hi,_⟩,_⟩ := l
  have inputs : Inputs q τ := ⟨lo,x,hi⟩
  have roots : Painted τ f q.sizes id := by
    intro j hj
    have e := (arr j {bytes := color f q.sizes j} (by simp [cells,js,hj])).2.2
    simpa only [Nat.zero_add,id] using e
  refine ⟨τ,r,inputs,lo,roots,?_⟩
  intro u _
  apply entry_iff.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    change Projection.Array _ (τ.lists (0+j))
    rw [Nat.zero_add,show τ.lists j = _ from roots j hj]
    exact Grid.paint_ok (dye_small f j)
  simp only [pick,inputs.i,inputs.x,inputs.j]
  exact ⟨fit bound.2.1,by unfold Word; decide,fit bound.2.2.1,Int.le_refl _,Int.le_refl _⟩

theorem Flexible.one (pre : Flexible q active s i k hs) : ∃ f, Reach q f s i k hs := by
  obtain ⟨f,_,hit⟩ := pre (fun _ => true)
  exact ⟨f,hit⟩

theorem Flexible.after (pre : Flexible q active s i k hs) (skip : ∀ f, Skip q f i k s p) :
    Flexible q active p.next i k (hs ++ p.facts) := by
  intro req
  obtain ⟨f,matchF,access⟩ := pre req
  obtain ⟨xs,width,tr⟩ := skip f
  refine ⟨f,matchF,?_⟩
  intro ys
  obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := access (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  refine ⟨τ,r,inputs,idx,(tr τ p.next.base (Nat.le_refl _) inputs idx roots l).2,?_⟩
  intro u later
  exact holds_append.mpr ⟨ready u (by omega),(tr τ u later inputs idx roots l).1⟩

theorem Flexible.body (body : Code) (cut : a.js = cuts q.sizes.length body)
    (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Flexible q active a.s i k hs) (lt : n < a.cap) (lim : a.cap < 2^64) :
    Flexible q (active.filter fun j => !(body.writes j)) a.inside (a.r+3) n (hs ++ a.body) := by
  intro req
  obtain ⟨f,matchF,access⟩ := pre req
  let g := fun j => if body.writes j then req j else f j
  refine ⟨g,?_,?_⟩
  · intro j off
    unfold g
    split
    · rfl
    · rename_i no
      apply matchF
      intro mem
      exact off (List.mem_filter.mpr ⟨mem,by simp [no]⟩)
  intro ys
  obtain ⟨τ,lay,inputs,_,roots,ready⟩ :=
    access (a.values q g (n+1) ++ scalar n :: scalar n :: ys)
  have retained : ∀ j, j < q.sizes.length → j ∉ a.js →
      τ.lists (a.s.root j) = color g q.sizes j := by
    intro j hj off
    rw [cut] at off
    have no : ¬ body.writes j = true := fun hit => off (mem_cuts.mpr ⟨hj,hit⟩)
    rw [roots j hj]
    simp [color,dye,g,no]
  obtain ⟨cut,rest⟩ := fills_append.mp lay
  rw [Cut.width] at rest
  obtain ⟨first,next⟩ := fills_cons.mp rest
  obtain ⟨last,out⟩ := fills_cons.mp next
  obtain ⟨_,current,val⟩ := a.model eq bound lt lim inputs retained cut 0
  have step := Grid.down_model (ρ := τ) (u := a.r) lt lim val first.1 last.1
  refine ⟨τ,out,inputs,last.1,current,?_⟩
  intro u later
  change a.r+4 ≤ u at later
  refine holds_append.mpr ⟨ready u (by unfold Cut.r at later; omega),holds_append.mpr
    ⟨(a.model eq bound lt lim inputs retained cut u).1,Grid.down_iff.mpr
      ((Grid.down_iff (ρ := τ)).mp step)⟩⟩

theorem Flexible.arm (bound : q.Bounded) (pre : Flexible q active s i k hs)
    (fresh : r ∉ active) (root : r < q.sizes.length) (lo : 0 < t) (hi : t < 256)
    (safe : k+o < Forest.size q.sizes r) (side : Bool)
    (base : w.base = s.base+4) (same : w.root = s.root) :
    Flexible q (r::active) w i k (hs ++ (load s i r o).facts ++
      [Multi.guardFact (s.base+3) (s.base+2) t,Cross.test (s.base+3) side]) := by
  intro req
  obtain ⟨f,matchF,access⟩ := pre (fun j => if j = r then side else req j)
  have test : f r = side := by simpa using matchF r fresh
  refine ⟨f,?_,?_⟩
  · intro j notin
    simp only [List.mem_cons,not_or] at notin
    exact (matchF _ notin.2).trans (if_neg notin.1)
  intro ys
  obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := access (sample f r k o ++ ys)
  obtain ⟨l,out⟩ := fills_append.mp lay
  rw [show (sample f r k o).length = 4 by rfl,← base] at out
  refine ⟨τ,out,inputs,idx,same.symm ▸ roots,?_⟩
  intro u later
  obtain ⟨read,flag,eq⟩ := sample_ok bound root lo hi safe idx roots l u
  exact holds_append.mpr ⟨holds_append.mpr ⟨ready u (by omega),read⟩,
    holds_cons.mpr ⟨flag,Cross.holds_one.mpr (eq.trans test)⟩⟩

theorem guard_bound (pre : Flexible q active s i k hs)
    (root : r < q.sizes.length) (good : Valid ((load s i r o).emit vs hs)) :
    k+o < Forest.size q.sizes r := by
  obtain ⟨f,reach⟩ := pre.one
  obtain ⟨τ,lay,_,idx,roots,ready⟩ := reach [scalar (k+o)]
  have val : τ.ints s.base = ↑(k+o) := (fills_cons.mp lay).1.1
  have prior := ready _ (Nat.le_refl _)
  obtain ⟨first,last⟩ := valid_cons.mp good
  have eq : (Cross.add i o).eval (pick τ s.base) 0 = ↑(k+o) := by
    simp [Cross.add,E.eval,pick,idx]
  have small := (word_iff _ _ (Cross.add i o)).mp (first _ prior)
  rw [eq] at small
  have add : Holds (pick τ s.base) (Cross.asNum s.base (Cross.add i o)) := by
    rw [Cross.asNum_iff,eq]
    exact ⟨val,show Word 64 (τ.ints s.base) by rw [val]; exact small⟩
  have high : τ.ints s.base < ↑(τ.lists (s.root r)).length :=
    (valid_cons.mp last).1 (pick τ s.base) (holds_append.mpr ⟨prior,add⟩)
  rwa [val,roots.lengths r root,Int.ofNat_lt] at high

end Makoto.S1.Dispatch
