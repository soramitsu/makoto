import WovenCuts
import GridModels

/-! One valuation realizes an arbitrary pair of reached decrements.
The tail includes every range alias. Its well-formedness is established
one row at a time, without presupposing either cast or nonempty loan. -/
namespace Makoto.S1.Woven
open Projection
open Forest (size rootsOf roots_length roots_at)
open Multi (Cell Fills scalar fills_cons fills_append fit)
open Dispatch (Cut)

def headCells (q : Shape) (c : Int) :=
  rootsOf q.sizes ++ [scalar 0,scalar 0,scalar 0,{number := c}]

def step (a : Cut) (k : Nat) :=
  [scalar 0] ++ Grid.cutCells a.ns a.js 0 (k+1) ++ [scalar k,scalar k]

def table (q : Shape) (k : Int) :=
  (List.range (2*q.n)).map fun i => {number := if i % 2 = 0 then k else ↑(q.stop (i/2)) : Cell}

def sample (q : Shape) (a b : Nat) (c : Int) :=
  let k := place a b c
  headCells q c ++ step q.outer a ++ step q.inner b ++
  [scalar a,scalar b,{number := (a:Int)-b},{number := k},{number := k},{number := c},
   scalar 0,scalar 0,scalar 0] ++ table q k

variable {q : Shape} {ρ : Env} {a b : Nat} {c : Int}

theorem head_length : (headCells q c).length = q.n+4 := by simp [headCells,roots_length,Shape.n]

theorem step_length (cut : Cut) (k : Nat) :
    cut.s.base + (step cut k).length = cut.r+4 := by
  simp [step,Grid.cutCells,Grid.palette,Cut.r]
  omega

theorem step_ok {t : Cut} (seed : ρ.ints (Dispatch.seed t.second t.ns.length (t.ns.length+2)) = 0)
    (lim : t.cap < 2^64) (lt : a < t.cap) (h : Fills ρ t.s.base (step t a)) :
    Holds ρ t.body ∧ ρ.ints (t.r+3) = ↑a := by
  rw [step,fills_append,fills_append] at h
  have width : t.s.base + ([scalar 0] ++ Grid.cutCells t.ns t.js 0 (a+1)).length = t.r+2 := by
    simp [Grid.cutCells,Grid.palette,Cut.r,Nat.add_assoc]
    omega
  rw [width] at h
  simp only [fills_cons,Cell.read,scalar,List.length_cons,List.length_nil] at h
  obtain ⟨⟨⟨⟨start,_⟩,_⟩,cells⟩,⟨d,_⟩,⟨v,_⟩,_⟩ := h
  obtain ⟨arr,guard,val⟩ := Grid.counter_model (by decide) lt lim cells
  simp only [Nat.succ_pos,decide_true] at guard
  have init : Holds ρ t.init := Cross.asNum_iff.mpr
    ⟨start.trans seed.symm,by rw [start]; unfold Word; decide⟩
  exact ⟨holds_append.mpr ⟨holds_append.mpr ⟨holds_append.mpr
    ⟨init,Grid.cutFacts_iff.mpr arr⟩,guard⟩,Grid.down_model lt lim val d v⟩,v⟩

structure Model (q : Shape) (ρ : Env) (a b : Nat) (c : Int) : Prop where
  context : Holds ρ q.context
  grant : Holds ρ (q.before.s.grant q.n)
  first : ρ.ints (q.outer.r+3) = ↑a
  second : ρ.ints (q.inner.r+3) = ↑b
  bias : ρ.ints (q.n+3) = c
  x : ρ.ints q.u0 = ↑a
  y : ρ.ints (q.u0+1) = ↑b
  diff : ρ.ints (q.u0+2) = (a:Int)-b
  sum : ρ.ints (q.u0+3) = place a b c
  k : ρ.ints (q.u0+4) = place a b c
  m : ρ.ints (q.u0+5) = c
  aliases : ∀ j < q.n, ρ.ints (q.before.slot j) = place a b c ∧
    ρ.ints (q.before.slot j+1) = ↑(q.stop j)

theorem table_ok {k : Int} (h : Fills ρ (q.u0+9) (table q k)) (j : Nat) (lt : j < q.n) :
    ρ.ints (q.before.slot j) = k ∧ ρ.ints (q.before.slot j+1) = ↑(q.stop j) := by
  have atI (i : Nat) (hi : i < 2*q.n) :=
    (h i {number := if i % 2 = 0 then k else ↑(q.stop (i/2))} (by simp [table,hi])).1
  have x := atI (2*j) (by omega)
  have y := atI (2*j+1) (by omega)
  rw [show q.before.slot j = q.u0+9+2*j by rfl,x,Nat.add_assoc _ (2*j) 1,y]
  simp [show (2*j+1)/2 = j by omega]

set_option maxHeartbeats 1500000 in
theorem realize (bound : q.Bounded) (x : a < q.u) (y : b < q.v)
    (l : q.low ≤ c) (u : c ≤ q.high) :
    ∃ ρ, Model q ρ a b c := by
  let τ := Multi.envOf (sample q a b c)
  let ρ := Chain.pick τ q.before.s.base
  have fill : Fills ρ 0 (sample q a b c) := Multi.full _
  have w : (headCells q c ++ step q.outer a).length = q.inner.s.base := by
    rw [List.length_append,head_length]; exact step_length q.outer a
  have v : (headCells q c ++ step q.outer a ++ step q.inner b).length = q.u0 := by
    rw [List.length_append,w]; exact step_length q.inner b
  simp only [sample,fills_append,Nat.zero_add,List.length_append] at fill
  rw [List.length_append] at w
  rw [List.length_append,List.length_append] at v
  rw [v,w,head_length] at fill
  obtain ⟨⟨⟨⟨entry,one⟩,two⟩,body⟩,tail⟩ := fill
  rw [headCells,fills_append,roots_length,Nat.zero_add] at entry
  simp only [fills_cons,Cell.read,scalar] at entry body
  obtain ⟨arrays,⟨i,_⟩,⟨z,_⟩,⟨j,_⟩,⟨bias,_⟩,_⟩ := entry
  obtain ⟨⟨r,_⟩,⟨s,_⟩,⟨d,_⟩,⟨h,_⟩,⟨k,_⟩,⟨m,_⟩,_,_,⟨val,_⟩,_⟩ := body
  have small := bound.2.2.1
  have limit := bound.2.2.2.1
  obtain ⟨left,ha⟩ := step_ok (t := q.outer) i (show q.u < 2^64 by omega) x one
  obtain ⟨right,hb⟩ := step_ok (t := q.inner) j (show q.v < 2^64 by omega) y two
  have begin : Holds ρ q.entry := by
    apply entry_iff.mpr
    change ρ.ints q.n = _ at i
    change ρ.ints (q.n+1) = _ at z
    change ρ.ints (q.n+2) = _ at j
    change ρ.ints (q.n+3) = _ at bias
    rw [i,z,j,bias]
    refine ⟨?_,fit (by decide),by unfold Word; decide,fit (by decide),?_,
      Int.natCast_nonneg _,Int.natCast_nonneg _,l,u⟩
    · intro t ht
      rw [roots_at arrays t ht]
      exact Multi.array_zero _
    have bounds : (SignedSlice.Bounds.mk q.low q.high).Ordered := bound.2.2.2.2.1
    simp only [SignedSlice.Bounds.Ordered,SignedScale.Word] at bounds
    unfold SignedScale.Word
    omega
  exact ⟨ρ,⟨holds_append.mpr ⟨holds_append.mpr ⟨begin,left⟩,right⟩,
    Forest.granted (ρ := τ) (s := q.before.s) z val,ha,hb,bias,r,s,d,h,k,m,table_ok tail⟩⟩

end Makoto.S1.Woven
