import DataLemmaDigits

/-! A model of the observations used by the writer laws. It only interprets
    the three specified applications on nonnegative widths. The remaining
    functions in the linked package need independent interpretations. -/
namespace Makoto.S1.Raw.Full.Goal.DigitLaw
open Schema
set_option autoImplicit false

private def predicate : Nat → List Image → Prop
  | 70,[s,a,n,r,marker,v] => digits s r.num marker.num n.num.toNat a.num v.num
  | _,_ => False

private noncomputable def interpretation : Nat → List Image → Image
  | 69,[r,n] => .int (r.num ^ n.num.toNat)
  | 71,[s,a,n] => .int (little s n.num.toNat a.num)
  | i,args => judged (predicate i args)

@[reducible] noncomputable def model : Meaning := ⟨interpretation,predicate⟩

theorem modelLaws : Laws model := by
  constructor
  · intro r n
    change interpretation 69 [.int r,.int n] = _
    simp [interpretation]
  · intro s a r b v n
    change predicate 70 [s,.int a,.int n,.int r,.int b,.int v] ↔ _
    simp [predicate]
  · intro s a n
    change interpretation 71 [s,.int a,.int n] = _
    simp [interpretation]

/-- A direct instance, requiring no hypothesis about the other 83
    functions. Any full interpretation obeying the linked definitions
    also satisfies these laws by `DigitLaw.ofFollows`. -/
theorem localValid {p : Program} {g : Obligation} (ok : accepts p g = true) :
    @Obligation.Valid model p g := validFor (m := model) modelLaws ok

#print axioms modelLaws
#print axioms localValid
end Makoto.S1.Raw.Full.Goal.DigitLaw
