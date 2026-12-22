import BlendJoin
import BlendIndex
import ForestPosts

/-! Prove validity in source order. An unreachable loop or branch arm
still has a complete inventory, but no valuation satisfies its prefix. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Lengths Cursor Piece)
open Cross (Vars Facts)

variable {q : Shape} {s : Cursor} {p : Piece} {c : Code}
  {i d : Nat} {vs : Vars} {hs : Facts}

set_option maxHeartbeats 1200000

theorem Cut.decrement {a : Cut} {ρ : Env} (h : Holds ρ a.facts) : Holds ρ a.toCut.body :=
  (holds_append.mp (holds_append.mp (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1).1).1

theorem Cut.valid {a : Cut} {body more : Code} (eq : a.ns = q.sizes)
    (slot : a.f < q.factors.length)
    (pre : Ready q a.s a.parent (.loop a.second a.cap a.f body more) hs)
    (inner : Valid (p.emit (vs ++ a.vars) (hs ++ a.facts))) :
    Valid ((a.block p).emit vs hs) := by
  simp only [block,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,inner⟩
  · intro τ h
    obtain ⟨prior,init⟩ := holds_append.mp h
    obtain ⟨entry,_,_,_,_,_,le,_⟩ := pre τ prior
    obtain ⟨_,_,l,m,_⟩ := entry_info entry
    have val := (Cross.asNum_iff.mp init).1
    change τ.ints a.s.base = τ.ints (seed a.second a.ns.length (a.ns.length+2)) at val
    change τ.ints a.s.base ≤ ↑a.cap
    rw [eq] at val
    unfold seed at val le
    split at val <;> simp_all only [↓reduceIte,Bool.false_eq_true] <;> omega
  · intro τ h
    have facts := (holds_append.mp (holds_append.mp h).1).2
    exact (Dispatch.Cut.sub_ok (a := a.toCut) (a.decrement facts)).1
  · intro τ h
    have facts := (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).2
    exact (Dispatch.Cut.sub_ok (a := a.toCut) (a.decrement facts)).2.1
  · intro τ h
    exact Grid.dec_word (holds_append.mp (holds_append.mp h).2).2
  · intro τ h
    obtain ⟨ctx,down⟩ := holds_append.mp h
    exact SignedSlice.signed_iff.mpr (a.limits eq slot pre ctx down).1
  · intro τ h
    obtain ⟨ctx,parent⟩ := holds_append.mp h
    exact SignedSlice.signed_iff.mpr (a.limits eq slot pre ctx (holds_append.mp parent).1).2.1
  · intro τ h
    obtain ⟨ctx,count⟩ := holds_append.mp h
    apply SignedSlice.signed_iff.mpr
    rw [a.product_eq count]
    exact (a.limits eq slot pre ctx (holds_append.mp (holds_append.mp count).1).1).2.2.1
  · intro τ h
    obtain ⟨ctx,w⟩ := holds_append.mp h
    apply SignedSlice.signed_iff.mpr
    rw [a.sum_eq w]
    exact (a.limits eq slot pre ctx (holds_append.mp (holds_append.mp
      (holds_append.mp w).1).1).1).2.2.2.1
  · intro τ h
    obtain ⟨ctx,all⟩ := holds_append.mp h
    apply (word_iff _ _ _).mpr
    change Word 64 (τ.ints (a.r+7))
    rw [a.total_eq all]
    exact (a.limits eq slot pre ctx (holds_append.mp (holds_append.mp
      (holds_append.mp (holds_append.mp all).1).1).1).1).2.2.2.2.1

theorem Code.sufficient (small : ∀ n ∈ q.sizes, n ≤ 65535)
    (ord : c.Bounded q.sizes.length q.factors.length) (pre : Ready q s i c hs) :
    Valid ((c.gen q.sizes i d s).emit vs hs) := by
  induction c generalizing i s d vs hs with
  | done => exact valid_nil
  | call g more ih =>
    refine ArrayCall.valid_append.mpr ⟨Forest.rows_valid small ord.1 ?_,
      ih ord.2 ?_⟩
    · intro τ h
      obtain ⟨_,lens,k,_,val,_,fit,_⟩ := pre τ h
      exact ⟨lens,k,val,fit⟩
    · intro τ h
      obtain ⟨l,r⟩ := holds_append.mp h
      obtain ⟨e,lens,k,hist,idx,seen,_,ok⟩ := pre τ l
      exact ⟨e,Forest.after_lengths lens r,k,across hist k g,idx,seen.call idx r,ok⟩
  | loop flag v f body more left right =>
    let a : Cut := ⟨⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩,i,f⟩
    let part := body.gen q.sizes (a.r+8) (d+1) a.inside
    refine ArrayCall.valid_append.mpr ⟨?_,right ord.2.2.2 ?_⟩
    · exact Cut.valid (a := a) (p := part) rfl ord.2.1 pre
        (left ord.2.2.1 (Cut.descend (a := a) rfl ord.2.1 rfl pre))
    · intro τ h
      obtain ⟨prior,cut⟩ := holds_append.mp h
      obtain ⟨entry,len,k,hist,idx,seen,_,_,ok⟩ := pre τ prior
      refine ⟨entry,Dispatch.Cut.lengths (a := a.toCut) len cut,k,retain hist body.writes,idx,seen.after ?_,ok⟩
      intro j off
      simp [Cut.outside,Dispatch.Cut.root,mem_cuts,off]
  | branch r o t y z more left right next =>
    obtain ⟨root,_,_,_,byes,bno,bmore⟩ := ord
    rw [gen]
    refine ArrayCall.valid_append.mpr ⟨Dispatch.load_valid small root ?_,ArrayCall.valid_append.mpr
      ⟨ArrayCall.valid_append.mpr
        ⟨left byes ?_,
         right bno ?_⟩,
        next bmore ?_⟩⟩
    · intro τ h
      obtain ⟨_,len,k,_,idx,_,hi,_⟩ := pre τ h
      exact ⟨len,k,idx,hi⟩
    · intro τ h
      obtain ⟨prior,choice⟩ := holds_append.mp h
      obtain ⟨ctx,read⟩ := holds_append.mp prior
      obtain ⟨entry,len,k,hist,idx,seen,_,ok,_⟩ := pre τ ctx
      obtain ⟨can,now⟩ := Cells.observe (s := s) seen idx read choice
      exact ⟨entry,len,k,⟨r,k+o,t,true⟩::hist,idx,now,ok can⟩
    · intro τ h
      obtain ⟨prior,choice⟩ := holds_append.mp h
      obtain ⟨ctx,read⟩ := holds_append.mp prior
      obtain ⟨entry,len,k,hist,idx,seen,_,_,ok,_⟩ := pre τ ctx
      obtain ⟨can,now⟩ := Cells.observe (s := s) seen idx read choice
      exact ⟨entry,len,k,⟨r,k+o,t,false⟩::hist,idx,now,ok can⟩
    · intro τ h
      obtain ⟨prior,join⟩ := holds_append.mp h
      obtain ⟨entry,len,k,hist,idx,seen,_,_,_,ok⟩ := pre τ (holds_append.mp prior).1
      refine ⟨entry,Forest.join_lengths ?_ ?_ join,k,shared hist k y z,idx,?_,ok⟩
      · exact fun ys => Code.lengths len ys
      · exact fun zs => Code.lengths len zs
      intro p hp
      obtain ⟨mem,keep⟩ := List.mem_filter.mp hp
      obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp keep
      have one : Cells τ s.root [p] := by simpa [Cells] using seen p mem
      refine Cells.join (ns := q.sizes) (p := p) ?_ ?_ ?_ join p List.mem_cons_self
      · intro hi
        rw [Code.stable (Code.off_high byes hi),Code.stable (Code.off_high bno hi)]
        rfl
      · intro chosen
        exact Code.preserves byes l idx one chosen
      intro chosen
      exact Code.preserves bno h idx one chosen

theorem Shape.Guarded.sufficient (bound : q.Bounded) (safe : q.Guarded) (posts : q.PostsOK) :
    Valid q.goals := by
  refine ArrayCall.valid_append.mpr ⟨ArrayCall.valid_append.mpr ⟨Chain.helper_valid,
    Code.sufficient bound.1 bound.2.2.2.2.2.1 (first_ready safe)⟩,?_⟩
  intro r mem τ h
  obtain ⟨⟨item,j⟩,atJ,rfl⟩ := List.mem_map.mp mem
  have found : item ∈ q.posts := by
    rw [← List.zipIdx_map_fst 0 q.posts]
    exact List.mem_map_of_mem (f := Prod.fst) atJ
  obtain ⟨pre,after⟩ := holds_append.mp h
  have len := Code.lengths (s := startCursor q.sizes.length q.factors.length)
    (entry_info pre).1 after
  exact Cross.length_iff.mpr ((len _ (Shape.post_roots bound item found)).trans (posts item found))

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) (posts : q.PostsOK) :
    Valid q.goals := safe.guarded.sufficient bound posts

end Makoto.S1.Blend
