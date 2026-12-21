import InterleaveReach
import ForestPosts

/-! Probe each call after declining earlier allocations. The largest
product is attained exactly at the invariant cap, before testing any
allocation in that body. Loop exits always have a zero-counter model. -/
namespace Makoto.S1.Interleave
open Projection
open Forest (Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {s : Cursor} {i k d n : Nat} {c : Code} {a : Cut}
  {hs : Facts} {vs : Vars} {p : Piece}

theorem entry_bound (eq : a.ns = q.sizes) (bound : q.Bounded)
    (pre : Reach q a.s i k hs)
    (good : ∀ τ, Holds τ (hs ++ a.init) → (Cross.less a.s.base a.cap).eval τ 0) :
    seed a.second q.l q.m ≤ a.cap := by
  obtain ⟨τ,lay,inputs,_,_,ready⟩ :=
    pre [Multi.scalar (seed a.second q.l q.m)]
  have val : τ.ints a.s.base = ↑(seed a.second q.l q.m) := (Multi.fills_cons.mp lay).1.1
  have proof := good _ (holds_append.mpr
    ⟨ready _ (Nat.le_refl _),a.init_ok eq bound inputs val _⟩)
  change τ.ints a.s.base ≤ ↑a.cap at proof
  rwa [val,Int.ofNat_le] at proof

theorem product_bound (eq : a.ns = q.sizes)
    (pre : Reach q a.afterSub (a.r+3) n (hs ++ a.sub))
    (good : ∀ τ, Holds τ (hs ++ a.sub) → (word 64 a.product).eval τ 0) :
    n*q.maxScale < 2^64 := by
  obtain ⟨τ,_,inputs,idx,_,ready⟩ := pre []
  have proof := (word_iff _ _ _).mp (good _ (ready _ (Nat.le_refl _)))
  rw [product_eq eq inputs idx] at proof
  have h := Int.ofNat_le.mp proof.2
  exact Nat.lt_succ_of_le h

theorem Code.necessary (bound : q.Bounded) (ord : c.Bounded q.sizes.length)
    (good : Valid ((c.gen q.sizes i d s).emit vs hs)) (pre : Reach q s i k hs) :
    c.Accept q k := by
  induction c generalizing i k d s vs hs with
  | done => trivial
  | call g more ih =>
    obtain ⟨check,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨τ,lay,inputs,idx,zero,ready⟩ := pre (g.probe k)
    exact ⟨Forest.rows_necessary ord.1 check (ready _ (Nat.le_refl _)) idx inputs.x zero lay,
      ih ord.2 rest (pre.after (Forest.single_skip ord.1))⟩
  | loop flag v body more left right =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩
    let part := body.gen q.sizes (a.r+4) (d+1) a.inside
    obtain ⟨block,rest⟩ := ArrayCall.valid_append.mp good
    change Valid ((a.block part).emit vs hs) at block
    simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at block
    obtain ⟨⟨enter,_,_,_,mul⟩,inside⟩ := block
    refine ⟨entry_bound (a := a) rfl bound pre enter,?_,?_⟩
    · intro pos
      have sub := pre.sub (a := a) rfl bound (n := v-1) (by change v-1 < v; omega) ord.1
      have fit := product_bound rfl sub mul
      exact ⟨fit,left ord.2.1 inside (sub.body rfl fit)⟩
    · exact right ord.2.2 rest (pre.cut (a := a) true rfl bound (Nat.zero_le _) ord.1)

theorem Code.exit_reach (bound : q.Bounded) (ord : c.Bounded q.sizes.length)
    (pre : Reach q s i k hs) :
    Reach q (c.gen q.sizes i d s).next i k (hs ++ (c.gen q.sizes i d s).facts) := by
  induction c generalizing d s hs with
  | done => simpa only [gen,List.append_nil] using pre
  | call g more ih =>
    rw [gen,Piece.seq,← List.append_assoc]
    exact ih ord.2 (pre.after (Forest.single_skip ord.1))
  | loop flag v body more _ ih =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩
    rw [gen,Piece.seq,← List.append_assoc]
    exact ih ord.2.2 (pre.cut (a := a) true rfl bound (Nat.zero_le _) ord.1)

theorem Shape.exit_iff (bound : q.Bounded) : Valid q.exit ↔ q.PostsOK := by
  let f : Forest.Shape := ⟨q.sizes,.straight q.l,.done,q.posts⟩
  apply Forest.posts_iff (q := f) (site := q.piece.next.site) (hs := q.entry ++ q.piece.facts)
    (rs := q.piece.next.root) (vs := inputs q.sizes.length ++ q.piece.vars)
    (Shape.post_roots bound)
  · obtain ⟨τ,_,_,_,_,ready⟩ :=
      Code.exit_reach (d := 0) bound bound.2.2.2.2.1 (first_reach bound) []
    exact ⟨_,ready _ (Nat.le_refl _)⟩
  · intro τ h
    obtain ⟨entry,after⟩ := holds_append.mp h
    apply Code.lengths _ after
    intro j hj
    simpa only [Nat.zero_add] using ((entry_iff.mp entry).1 j hj).1

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.goals ↔ q.Safe ∧ q.PostsOK := by
  rw [goals,ArrayCall.valid_append,ArrayCall.valid_append,Shape.exit_iff bound]
  constructor
  · rintro ⟨⟨_,good⟩,posts⟩
    exact ⟨Code.necessary bound bound.2.2.2.2.1 good (first_reach bound),posts⟩
  · rintro ⟨safe,posts⟩
    exact ⟨⟨Chain.helper_valid,Code.sufficient bound.1 bound.2.2.2.2.1 (first_ready safe)⟩,posts⟩

end Makoto.S1.Interleave
