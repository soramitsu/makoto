import WovenCuts

/-! The post-call branch reads the joined version of root one.
Range checks in the guarded arm use that same joined frame. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts)
open Forest (Lengths)
open SignedSlice (signed_iff bind_iff cast_iff)

variable {q : Shape} {vs : Vars} {hs : Facts} {ρ : Env}

theorem calls_valid (b : q.Bounded) (ready : ∀ τ, Holds τ hs →
    (Room q (τ.ints q.before.pos) ∧ Lengths τ q.sizes q.inner.root) ∧
    Room q (τ.ints q.later.pos)) : Valid (q.calls.emit vs hs) := by
  refine ArrayCall.valid_append.mpr ⟨Site.sufficient (a := q.before) (fun τ h => (ready τ h).1),?_⟩
  refine ArrayCall.valid_append.mpr ⟨valid_cons.mpr ⟨?_,valid_nil⟩,?_⟩
  · intro τ h
    obtain ⟨prior,after⟩ := holds_append.mp h
    obtain ⟨r,len⟩ := (ready τ prior).1
    have next := Site.lengths (a := q.before) len after
    have lt : 1 < q.n := Nat.lt_of_lt_of_le (by decide) b.1
    change τ.ints q.before.pos < ↑(τ.lists (q.before.next.root 1)).length
    rw [next _ lt]
    exact Int.lt_of_lt_of_le (r.fits _ lt).1 (Int.ofNat_le.mpr (r.fits _ lt).2)
  refine ArrayCall.valid_append.mpr ⟨Site.sufficient (a := q.later) ?_,valid_nil⟩
  intro τ h
  obtain ⟨prior,after⟩ := holds_append.mp (holds_append.mp (holds_append.mp h).1).1
  obtain ⟨⟨_,len⟩,r⟩ := ready τ prior
  exact ⟨r,Site.lengths (a := q.before) len after⟩

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  rw [body_iff]
  simp only [compute,SignedTree.prepend,valid_cons,Row.valid,row]
  have caps := And.intro bound.2.2.1 bound.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_,calls_valid bound ?_⟩
  · intro τ h
    obtain ⟨_,_,_,a,b,x,y,lt,le⟩ := inside h
    apply signed_iff.mpr
    simp only [E.eval,x,SignedScale.Word]
    omega
  · intro τ h
    obtain ⟨_,_,_,a,b,x,y,lt,le⟩ := inside (holds_append.mp h).1
    apply signed_iff.mpr
    simp only [E.eval,y,SignedScale.Word]
    omega
  · intro τ h
    simp only [holds_append,bind_iff,E.eval] at h
    obtain ⟨⟨base,x,_⟩,y,_⟩ := h
    obtain ⟨_,_,_,a,b,ha,hb,lt,le⟩ := inside base
    apply signed_iff.mpr
    simp only [E.eval,x,y,SignedScale.Word]
    omega
  · intro τ h
    simp only [holds_append,bind_iff,E.eval] at h
    obtain ⟨⟨⟨base,x,_⟩,y,_⟩,d,_⟩ := h
    obtain ⟨_,l,u,a,b,ha,hb,lt,le⟩ := inside base
    apply signed_iff.mpr
    simp only [E.eval,d,x,y,ha,hb]
    exact (room safe lt le l u).1.small bound
  · intro τ h
    simp only [holds_append,bind_iff,E.eval] at h
    obtain ⟨⟨⟨⟨base,x,_⟩,y,_⟩,d,_⟩,e,_⟩ := h
    obtain ⟨_,l,u,a,b,ha,hb,lt,le⟩ := inside base
    apply (word_iff _ _ _).mpr
    simp only [E.eval,e,d,x,y,ha,hb]
    exact (room safe lt le l u).1.word bound
  · intro τ h
    simp only [holds_append] at h
    obtain ⟨_,l,u,a,b,ha,hb,lt,le⟩ := inside h.1.1.1.1.1
    exact (word_iff _ _ _).mpr ((room safe lt le l u).2.word bound)
  intro τ h
  simp only [holds_append,bind_iff,cast_iff,E.eval] at h
  obtain ⟨⟨⟨⟨⟨⟨base,x,_⟩,y,_⟩,d,_⟩,e,_⟩,k,_⟩,m,_⟩ := h
  obtain ⟨len,l,u,a,b,ha,hb,lt,le⟩ := inside base
  change (Room q (τ.ints (q.u0+4)) ∧ _) ∧ Room q (τ.ints (q.u0+5))
  rw [k,e,d,x,y,ha,hb,m]
  exact ⟨⟨(room safe lt le l u).1,len⟩,(room safe lt le l u).2⟩

end Makoto.S1.Woven
