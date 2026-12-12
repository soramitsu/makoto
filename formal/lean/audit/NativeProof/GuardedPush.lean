import Makoto.V2

/-!
Guarded positive premises in the guarded-push evidence profile. The constructor
equation is supplied by the generated enum definition. Matching that declaration
and its arity to a Ukehi term remains part of the trusted Rust translation.
-/
namespace NativeProof.GuardedPush

open Makoto
open Makoto.V2

variable {α ε : Type} {G : Prop}

/-- Both vector length and enum tag are observations of the same value. -/
theorem observe {β : Type} (f : β → Int) {x y : β} (h : G → x = y) :
    G → f x = f y := fun g => congrArg f (h g)

theorem constructorTag (tag : ε → Int) {result constructor : ε} {k : Int}
    (equation : tag constructor = k) (h : G → result = constructor) :
    G → tag result = k := fun g => (observe tag h g).trans equation

theorem pushedLength {before after : Vec α} {value : α}
    (h : G → after.elems = Seq.push before.elems value) :
    G → Seq.len after.elems = Seq.len before.elems + 1 := by
  intro g
  simp [h g, Seq.push, Seq.len]

/-- Recover the successful branch solely from the tested tag. In particular
the reserve call's boolean is arbitrary, and its failure branch need carry
no equation about the vector. -/
theorem joinedLength (ok : Bool) (tag : ε → Int) (before pushed moved joined : Vec α)
    (value : α) (failed errorResult selected answer : ε) (errorTag okTag : Int)
    (different : errorTag ≠ okTag)
    (push : ok = true → pushed.elems = Seq.push before.elems value)
    (move : ok = true → moved = pushed)
    (merge : ok = true → joined = moved)
    (error : ok = false → failed = errorResult)
    (equation : tag errorResult = errorTag)
    (selectError : ok = false → selected = failed)
    (save : answer = selected)
    (tested : tag answer = okTag) :
    0 < Seq.len joined.elems := by
  have success : ok = true := by
    cases ok with
    | true => rfl
    | false =>
      have bad := constructorTag tag equation error rfl
      rw [save, selectError rfl, bad] at tested
      exact False.elim (different tested)
  have m := observe (fun v : Vec α => Seq.len v.elems) move success
  have j := observe (fun v : Vec α => Seq.len v.elems) merge success
  dsimp only at j m
  rw [j, m, pushedLength push success]
  unfold Seq.len
  omega

/-- With the failure flag the guarded push alone permits an empty output. -/
theorem emptyOnFailure (value : α) :
    ∃ v : Vec α, (false = true → v.elems = Seq.push [] value) ∧ Seq.len v.elems = 0 := by
  exact ⟨⟨[], 0⟩, by simp, rfl⟩

end NativeProof.GuardedPush
