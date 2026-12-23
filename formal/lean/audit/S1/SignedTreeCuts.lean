import SignedTreeArithmetic

/-! The cut at depth d has fresh definitions for both written roots.
Its signed operation may use every surrounding countdown, including
several countdowns initialized from the same caller argument. -/
namespace Makoto.S1.SignedTree
open Projection
open Cross (Vars Facts array_ok)
open Forest (Lengths)
open SignedSlice (bounds Bounds signed_iff eval_literal)

set_option maxHeartbeats 1600000

variable {q : Shape} {ns : Nat → Nat} {h : Nat → Int} {ρ : Env} {d : Nat}
  {vs : Vars} {hs : Facts} {b : Bool} {bs : List Bool}

def Entry (q : Shape) (ρ : Env) :=
  Projection.Array q.n0 (ρ.lists 0) ∧ Projection.Array q.n1 (ρ.lists 1) ∧
  Projection.Array q.n2 (ρ.lists 2) ∧ Word 64 (ρ.ints 3) ∧ Word 8 (ρ.ints 4) ∧
  Word 64 (ρ.ints 5) ∧ ρ.ints 3 ≤ q.u ∧ ρ.ints 5 ≤ q.v ∧
  q.Input (fun i => ρ.ints (6+i))

theorem entry_iff : Holds ρ q.entry ↔ Entry q ρ := by
  simp only [Shape.entry,holds_append,holds_cons,holds_nil,array_ok,
    word_iff,Cross.less,E.eval,and_true,Entry]
  constructor
  · rintro ⟨⟨⟨⟨a,c,d,i,x,j⟩,words⟩,u,v⟩,limits⟩
    refine ⟨a,c,d,i,x,j,u,v,?_⟩
    intro k lt
    have ok := signed_iff.mp (words _ (List.mem_map_of_mem (List.mem_range.mpr lt)))
    have idx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
    have hs : Holds ρ (bounds q.factors[k] (6+k)) :=
      fun _ mem => limits _ (List.mem_flatMap.mpr ⟨_,idx,mem⟩)
    simp only [bounds,holds_cons,holds_nil,and_true,E.eval,eval_literal] at hs
    exact ⟨ok,hs⟩
  rintro ⟨a,c,d,i,x,j,u,v,inp⟩
  refine ⟨⟨⟨⟨a,c,d,i,x,j⟩,?_⟩,u,v⟩,?_⟩
  · intro t mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact signed_iff.mpr (inp k (List.mem_range.mp hk)).1
  intro t mem
  obtain ⟨⟨bound,k⟩,m,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp m)
  subst bound
  have hs : Holds ρ (bounds q.factors[k] (6+k)) := by
    simp only [bounds,holds_cons,holds_nil,and_true,E.eval,eval_literal]
    exact (inp k lt).2
  exact hs t hit

theorem initial_lengths (ctx : Entry q ρ) : Lengths ρ q.sizes (q.root 0) := by
  intro r lt
  change r < 3 at lt
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact ctx.1.1
  · exact ctx.2.1.1
  exact ctx.2.2.1.1

theorem next_lengths (len : Lengths ρ q.sizes (q.root d))
    (cut : Holds ρ (q.cut d b).body) : Lengths ρ q.sizes (q.root (d+1)) := by
  have lens := Dispatch.Cut.lengths (a := q.cut d b) len (holds_append.mp cut).1
  intro j lt
  change j < 3 at lt
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact lens 0 (by change _ < 3; decide)
  · simpa [Shape.root] using len 1 (by change _ < 3; decide)
  exact lens 2 (by change _ < 3; decide)

theorem cut_valid (p : Forest.Piece) (pre : ∀ τ, Holds τ hs → Entry q τ)
    (body : Valid (p.emit (vs ++ (q.cut d b).bodyVars) (hs ++ (q.cut d b).body))) :
    Valid (((q.cut d b).block p).emit vs hs) := by
  let a := q.cut d b
  simp only [Dispatch.Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,body⟩
  · intro τ h
    obtain ⟨before,init⟩ := holds_append.mp h
    obtain ⟨_,_,_,_,_,_,u,v,_⟩ := pre τ before
    have eq := (Cross.asNum_iff.mp init).1
    change τ.ints (q.atDepth d) = τ.ints (seed b 3 5) at eq
    change τ.ints (q.atDepth d) ≤ ↑(seed b q.u q.v)
    rw [eq]
    cases b
    · exact u
    exact v
  · exact fun _ h => (Dispatch.Cut.sub_ok (a := a)
      (holds_append.mp (holds_append.mp h).1).2).1
  · exact fun _ h => (Dispatch.Cut.sub_ok (a := a)
      (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).2).2.1
  exact fun _ h => Grid.dec_word (holds_append.mp (holds_append.mp h).2).2

def Below (q : Shape) (d : Nat) (ns : Nat → Nat) :=
  ∀ j < d, ∀ lt : j < q.loops.length, ns j < seed q.loops[j] q.u q.v

theorem next_count (pos : q.loops.drop d = b::bs) (old : Counted q ρ d ns)
    (low : Below q d ns) (body : Holds ρ (q.cut d b).body) :
    ∃ ns, Counted q ρ (d+1) ns ∧ Below q (d+1) ns := by
  obtain ⟨_,_,n,eq,lt⟩ := Dispatch.Cut.sub_ok (a := q.cut d b) body
  have atd : q.loops[d]? = some b := by
    have e : (q.loops.drop d)[0]? = some b := by rw [pos]; rfl
    rw [List.getElem?_drop,Nat.add_zero] at e
    exact e
  refine ⟨fun j => if j = d then n else ns j,?_,?_⟩
  · intro j hj
    dsimp only
    split
    · subst j
      exact eq
    exact old j (by omega)
  intro j hj inside
  dsimp only
  split
  · subst j
    rw [List.getElem?_eq_getElem inside,Option.some.injEq] at atd
    rw [atd]
    exact lt
  exact low j (by omega) inside

theorem nest_valid (bound : q.Bounded) (safe : q.Safe)
    (pos : q.loops.drop d = bs) (length : d+bs.length = q.loops.length)
    (pre : ∀ τ, Holds τ hs → Entry q τ ∧ Lengths τ q.sizes (q.root d) ∧
      ∃ ns, Counted q τ d ns ∧ Below q d ns) :
    Valid ((q.nest d bs).emit vs hs) := by
  induction bs generalizing d vs hs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at length
    subst d
    apply ops_valid bound bound.2.2.2.2.2.2.1 _ (Nat.zero_add _)
    intro τ h
    obtain ⟨ctx,len,c,ctr,lt⟩ := pre τ h
    have input := ctx.2.2.2.2.2.2.2.2
    have ok := safe c _ (fun j hj => lt j hj hj) input
    refine ⟨c,_,ctr,?_,len,fun j lt => (input j lt).1,ok⟩
    intro j inside
    change j < q.factors.length at inside
    simp only [Shape.addr,if_pos inside]
  | cons b bs ih =>
    rw [Shape.nest]
    apply cut_valid _ (fun _ h => (pre _ h).1)
    apply ih (d := d+1) (by rw [← List.drop_drop,pos]; rfl)
      (by simp only [List.length_cons] at length; omega)
    intro τ h
    obtain ⟨prior,cut⟩ := holds_append.mp h
    obtain ⟨ctx,len,c,ctr,lt⟩ := pre τ prior
    exact ⟨ctx,next_lengths len cut,next_count pos ctr lt cut⟩

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  apply ArrayCall.valid_append.mpr
  refine ⟨Chain.helper_valid,nest_valid bound safe rfl (Nat.zero_add _) ?_⟩
  intro τ h
  have ctx := entry_iff.mp h
  exact ⟨ctx,initial_lengths ctx,fun _ => 0,fun _ lt => by omega,fun _ lt => by omega⟩

end Makoto.S1.SignedTree
