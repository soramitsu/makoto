import SignedTreeCuts
import SignedTreeDecode

/-! Arbitrary counters admitted by the loop cuts and independent signed
inputs extend to valuations of the entire reached prefix. This includes
a grant path, regardless of the runtime choice at the allocation. -/
namespace Makoto.S1.SignedTree
open Projection
open Cross (Vars Facts)
open Multi (Cell Fills scalar bit zeros fit fills_cons fills_append array_zero)
open Blend.Actual (Space)

set_option maxHeartbeats 2000000

variable {q : Shape} {ns : Nat → Nat} {h : Nat → Int} {τ : Env} {d n : Nat}
  {vs : Vars} {hs : Facts} {b : Bool} {bs : List Bool}

def Prefix (q : Shape) (ns : Nat → Nat) (h : Nat → Int) (d : Nat) (hs : Facts) :=
  Space (q.atDepth d) fun τ => Holds τ hs ∧ Counted q τ d ns ∧
    Known q τ q.factors.length h ∧ Forest.Lengths τ q.sizes (q.root d) ∧
    τ.ints 3 = 0 ∧ τ.ints 4 = 0 ∧ τ.ints 5 = 0

theorem initial (q : Shape) (ns : Nat → Nat) (input : q.Input h) :
    Prefix q ns h 0 q.entry := by
  let roots : List Cell := [{bytes := zeros q.n0},{bytes := zeros q.n1},{bytes := zeros q.n2},
    scalar 0,scalar 0,scalar 0]
  let args := (List.range q.factors.length).map (fun i => ({number := h i} : Cell))
  apply (Space.empty.fill (roots ++ args)
    (by simp [roots,args,Shape.atDepth,Shape.base]; omega)).map
  rintro τ ⟨_,full,_⟩
  obtain ⟨base,slots⟩ := fills_append.mp full
  simp only [roots,fills_cons] at base
  obtain ⟨one,two,three,i,x,j,_⟩ := base
  have save (r : Nat) (lt : r < q.factors.length) : τ.ints (6+r) = h r :=
    (slots r {number := h r} (by simp [args,lt])).1
  have ctx : Entry q τ := by
    unfold Entry
    simp only [one.2.2,two.2.2,three.2.2,i.1,x.1,j.1,scalar]
    refine ⟨array_zero _,array_zero _,array_zero _,?_,?_,?_,?_,?_,?_⟩
    · unfold Word; decide
    · unfold Word; decide
    · unfold Word; decide
    · simp
    · simp
    intro r lt
    dsimp only
    rw [save r lt]
    exact input r lt
  refine ⟨entry_iff.mpr ctx,fun _ lt => by omega,?_,initial_lengths ctx,i.1,x.1,j.1⟩
  intro r lt
  rw [Shape.addr,if_pos lt]
  exact save r lt

def cells (q : Shape) (n : Nat) : List Cell :=
  [scalar 0,{bytes := zeros q.n0},{bytes := zeros q.n2},scalar (n+1),bit true,scalar n,scalar n]

theorem step (bound : q.Bounded) (lt : n < seed b q.u q.v)
    (zero : τ.ints 3 = 0) (zero' : τ.ints 5 = 0)
    (lay : Fills τ (q.atDepth d) (cells q n)) :
    Holds τ (q.cut d b).body ∧ τ.ints (q.atDepth d+6) = ↑n := by
  simp only [cells,fills_cons] at lay
  obtain ⟨base,one,two,ctr,flag,dec,next,_⟩ := lay
  have cap : seed b q.u q.v < 2^64 := by
    cases b
    · exact bound.2.2.2.1
    exact bound.2.2.2.2.1
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨holds_append.mpr ⟨?_,?_⟩,?_⟩,?_⟩,next.1⟩
  · apply Cross.asNum_iff.mpr
    change τ.ints (q.atDepth d) = τ.ints (seed b 3 5) ∧ Word 64 (τ.ints (q.atDepth d))
    rw [base.1]
    cases b
    · exact ⟨zero.symm,fit (by decide : 0 < 2^64)⟩
    exact ⟨zero'.symm,fit (by decide : 0 < 2^64)⟩
  · apply Grid.cutFacts_iff.mpr
    intro j mem
    change j ∈ [0,2] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · change Projection.Array q.n0 (τ.lists (q.atDepth d+1))
      rw [one.2.2]
      exact array_zero _
    change Projection.Array q.n2 (τ.lists (q.atDepth d+2))
    rw [two.2.2]
    exact array_zero _
  · apply Grid.counter_iff.mpr
    let r := q.atDepth d+3
    have idx : τ.ints r = ↑(n+1) := ctr.1
    have hit : τ.flags (r+1) = true := flag.2.1
    refine ⟨?_,?_,?_,hit⟩
    · exact idx.symm ▸ fit (show n+1 < 2^64 by omega)
    · exact idx.symm ▸ Int.ofNat_le.mpr lt
    exact hit.trans (decide_eq_true (by change τ.ints r > 0; omega)).symm
  apply Grid.down_iff.mpr
  let r := q.atDepth d+3
  have idx : τ.ints r = ↑(n+1) := ctr.1
  have sub : τ.ints (r+2) = ↑n := dec.1
  have last : τ.ints (r+3) = ↑n := next.1
  have small := fit (show n < 2^64 by omega)
  change (τ.ints (r+2) = τ.ints r - 1 ∧ Word 64 (τ.ints (r+2))) ∧
    τ.ints (r+3) = τ.ints (r+2) ∧ Word 64 (τ.ints (r+3))
  rw [idx,sub,last]
  exact ⟨⟨by omega,small⟩,rfl,small⟩

theorem Prefix.extend (pre : Prefix q ns h d hs) (bound : q.Bounded)
    (lt : ns d < seed b q.u q.v) :
    Prefix q ns h (d+1) (hs ++ (q.cut d b).body) := by
  apply (Space.fill pre (cells q (ns d)) (by simp [cells,Shape.atDepth]; omega)).map
  rintro τ ⟨⟨prior,old,known,len,i,x,j⟩,lay,_⟩
  obtain ⟨cut,eq⟩ := step bound lt i j lay
  refine ⟨holds_append.mpr ⟨prior,cut⟩,?_,known,next_lengths len cut,i,x,j⟩
  intro k hk
  by_cases e : k = d
  · subst k
    exact eq
  exact old k (by omega)

theorem nest_necessary (bound : q.Bounded) (cnt : q.Counts ns) (input : q.Input h)
    (pos : q.loops.drop d = bs) (length : d+bs.length = q.loops.length)
    (pre : Prefix q ns h d hs) (valid : Valid ((q.nest d bs).emit vs hs)) :
    Checked ns h q.factors.length q.ops ∧ q.Casts (q.results ns h) ∧ Fits q (q.results ns h) := by
  induction bs generalizing d vs hs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at length
    subst d
    exact ops_necessary (i := 0) bound bound.2.2.2.2.2.2.1 (fun j lt => (input j lt).1)
      (pre.map fun _ t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.2.1⟩) (Nat.zero_add _) valid
  | cons b bs ih =>
    have inside : d < q.loops.length := by simp only [List.length_cons] at length; omega
    have e : (q.loops.drop d)[0]? = some b := by rw [pos]; rfl
    rw [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem inside,Option.some.injEq] at e
    have lt := cnt d inside
    rw [e] at lt
    rw [Shape.nest,Dispatch.Cut.block] at valid
    exact ih (d := d+1) (by rw [← List.drop_drop,pos]; rfl)
      (by simp only [List.length_cons] at length; omega) (pre.extend bound lt)
      (ArrayCall.valid_append.mp valid).2

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  intro ns c cnt input
  exact nest_necessary bound cnt input rfl (Nat.zero_add _) (initial q ns input)
    (ArrayCall.valid_append.mp valid).2

theorem Shape.valid_iff (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.SignedTree
