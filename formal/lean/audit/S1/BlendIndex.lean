import BlendCells

/-! Recover the operand of each overflow goal from its own prefix.
No proof uses the range assumption introduced after the goal it proves. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Lengths Cursor)
open Cross (Facts)

def Ready (q : Shape) (s : Cursor) (i : Nat)
    (c : Code) (hs : Facts) :=
  ∀ ρ, Holds ρ hs → Holds ρ q.entry ∧ Lengths ρ q.sizes s.root ∧
    ∃ (k : Nat) (hist : List Test), ρ.ints i = ↑k ∧ Cells ρ s.root hist ∧ c.Path q k hist

namespace Cut
variable {a : Cut} {ρ : Env} {q : Shape} {hs : Facts}
    {body more : Code}

def term (a : Cut) (ρ : Env) := ρ.ints (a.r+3) * ρ.ints (a.ns.length+3+a.f)
def value (a : Cut) (ρ : Env) := ρ.ints a.parent + a.term ρ

theorem limits (eq : a.ns = q.sizes) (slot : a.f < q.factors.length)
    (pre : Ready q a.s a.parent (.loop a.second a.cap a.f body more) hs)
    (ctx : Holds ρ hs) (down : Holds ρ a.toCut.body) :
    SignedScale.Word (ρ.ints a.parent) ∧ SignedScale.Word (ρ.ints (a.r+3)) ∧
    SignedScale.Word (a.term ρ) ∧ SignedScale.Word (a.value ρ) ∧ Word 64 (a.value ρ) ∧
    ∃ hist, Cells ρ a.s.root hist ∧ body.Path q (a.value ρ).toNat (retain hist body.writes) := by
  obtain ⟨entry,_,k,hist,idx,seen,_,can,_⟩ := pre ρ ctx
  obtain ⟨_,_,n,val,lt⟩ := Dispatch.Cut.sub_ok down
  obtain ⟨ok,allowed⟩ := can (by omega)
  have input := (entry_info entry).2.2.2.2 _ slot
  obtain ⟨small,tiny,prod,sum,pos,inside⟩ := Band.eval ok (k := k) ⟨Nat.le_refl _,Nat.le_refl _⟩ lt input
  have valid := allowed _ (Band.mem_points.mpr inside)
  simp only [value,term,idx,val,eq]
  refine ⟨small,tiny,prod,sum,?_,hist,seen,valid⟩
  dsimp only at sum pos
  unfold SignedScale.Word at sum
  unfold Word
  omega

theorem product_eq (h : Holds ρ a.fromCount) :
    a.product.eval ρ 0 = a.term ρ := by
  have d := (SignedSlice.bind_iff.mp (holds_append.mp h).2).1
  simp only [product,term,E.eval,d]

theorem sum_eq (h : Holds ρ a.weighted) :
    a.sum.eval ρ 0 = a.value ρ := by
  obtain ⟨count,w⟩ := holds_append.mp h
  have x := (SignedSlice.bind_iff.mp (holds_append.mp (holds_append.mp count).1).2).1
  have mul := (SignedSlice.bind_iff.mp w).1.trans (product_eq count)
  simp only [sum,value,E.eval,x,mul]

theorem total_eq (h : Holds ρ a.total) :
    ρ.ints (a.r+7) = a.value ρ :=
  (SignedSlice.bind_iff.mp (holds_append.mp h).2).1.trans (sum_eq (holds_append.mp h).1)

theorem descend (eq : a.ns = q.sizes) (slot : a.f < q.factors.length)
    (roots : a.js = cuts q.sizes.length body)
    (pre : Ready q a.s a.parent (.loop a.second a.cap a.f body more) hs) :
    Ready q a.inside (a.r+8) body (hs ++ a.facts) := by
  intro τ h
  obtain ⟨ctx,block⟩ := holds_append.mp h
  obtain ⟨total,cast⟩ := holds_append.mp block
  have down := (holds_append.mp (holds_append.mp
    (holds_append.mp (holds_append.mp total).1).1).1).1
  obtain ⟨entry,lengths,_⟩ := pre τ ctx
  obtain ⟨_,_,_,_,_,hist,seen,accept⟩ := limits eq slot pre ctx down
  obtain ⟨num,lo,_⟩ := SignedSlice.cast_iff.mp cast
  have val := num.trans (total_eq total)
  refine ⟨entry,?_,(a.value τ).toNat,retain hist body.writes,by omega,seen.after (fun j off => ?_),accept⟩
  · rw [← eq] at lengths ⊢
    exact Dispatch.Cut.lengths (a := a.toCut) lengths (holds_append.mp down).1
  simp [inside,Dispatch.Cut.root,roots,mem_cuts,off]

end Cut

theorem first_ready {q : Shape} (safe : q.Guarded) :
    Ready q (startCursor q.sizes.length q.factors.length) q.sizes.length
      q.code q.entry := by
  intro τ h
  obtain ⟨len,lo,hi,_⟩ := entry_info h
  refine ⟨h,len,(τ.ints q.sizes.length).toNat,[],by omega,by simp [Cells],safe _ ?_⟩
  rw [Band.mem_points,Band.Has]
  dsimp
  omega

end Makoto.S1.Blend
