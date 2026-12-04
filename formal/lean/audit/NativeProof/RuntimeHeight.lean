import audit.NativeProof.RuntimeTrace

/-! Height of the independent evaluator versus the statement and loop ticks
in a finite successful typed Rust trace. The bounds cover empty branches,
nested calls, repeated loops and returns at any layer. -/
namespace NativeProof.RuntimeHeight
open RuntimeTrace

structure Cost (offset : Nat) where
  ticks : Nat
  height : Nat
  bound : height ≤ 2*ticks + offset

private def empty : Cost 1 := ⟨0,1,by decide⟩
private def primitive : Cost 2 := ⟨0,1,by decide⟩
private def descend (child : Cost 1) : Cost 2 :=
  ⟨child.ticks,child.height+1,by have := child.bound; omega⟩
private def next (a : Cost 2) (tail : Cost 1) : Cost 1 :=
  ⟨1+a.ticks+tail.ticks,1+max a.height tail.height,by have := a.bound; have := tail.bound; omega⟩
private def early (a : Cost 2) : Cost 1 :=
  ⟨1+a.ticks,1+a.height,by have := a.bound; omega⟩
private def head (h : Cost 1) : Cost 1 :=
  ⟨1+h.ticks,1+h.height,by have := h.bound; omega⟩
private def body (h b : Cost 1) : Cost 1 :=
  ⟨1+h.ticks+b.ticks,1+max h.height b.height,by have := h.bound; have := b.bound; omega⟩
private def again (h b rest : Cost 1) : Cost 1 :=
  ⟨1+h.ticks+b.ticks+rest.ticks,1+max h.height (max b.height rest.height),
    by have := h.bound; have := b.bound; have := rest.bound; omega⟩

noncomputable def blockCost (trace : Block p block s out) : Cost 1 := by
  refine Block.rec
    (motive_1 := fun _ _ _ _ => Cost 1)
    (motive_2 := fun _ _ _ _ => Cost 2)
    (motive_3 := fun _ _ _ _ _ _ => Cost 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trace
  · intro _; exact empty
  · intro _ _ _ _ _ _ _ a b; exact next a b
  · intro _ _ _ _ _ _ a; exact early a
  · intros; exact primitive
  · intros; exact primitive
  · intros; exact primitive
  · intro _ _ _ _ _ _ _ _ child; exact descend child
  · intro _ _ _ _ _ _ child; exact descend child
  · intros; exact primitive
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child; exact descend child
  · intro _ _ _ _ _ _ _ child; exact head child
  · intro _ _ _ _ _ _ _ child; exact head child
  · intro _ _ _ _ _ _ _ _ _ _ h b; exact body h b
  · intro _ _ _ _ _ _ _ _ _ _ _ h b rest; exact again h b rest

theorem sufficient_height (trace : Block p block s out) (gas : Nat) (live : (blockCost trace).ticks ≤ gas) :
    (blockCost trace).height ≤ 2*gas+1 := by
  have bound := (blockCost trace).bound
  omega

end NativeProof.RuntimeHeight
