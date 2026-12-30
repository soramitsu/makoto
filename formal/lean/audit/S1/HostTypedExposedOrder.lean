import HostTypedExposedFields

/-! Compare the two recorded counters. Both verdicts are observable
    even when the original interpretation would use a default. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
open Schema HostLive EchoLock Goal.Package
open Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {p : Schema.Program} {m : Meaning} {w : View} {v : Value}
    {e a b : Spec} {x y : Int} {j : Nat} {c : Clause} {s : Span}


variable {q : Bool}

theorem comparison (left : @mean m p w (operand a) = .int x ∧
    Specifications.Bounds.clear (operand a) = true)
    (right : @mean m p w (operand b) = .int y ∧ Specifications.Bounds.clear (operand b) = true)
    (plain : Refinements.ordinary ⟨.Binary .Le a b,.Bool,s⟩ ≠ true)
    (order : decide (x ≤ y) = q) :
    ReadsAs p m w (expression ⟨.Binary .Le a b,.Bool,s⟩) (.bool q) := by
  rw [expression,if_neg plain]
  change ReadsAs p m w ⟨.Binary .Le (operand a) (operand b),.Bool,s⟩ _
  have h := @ReadsAs.atom p m w (⟨.Binary .Le (operand a) (operand b),.Bool,s⟩)
    (by simp [Specifications.Bounds.clear,left.2,right.2])
  rw [mean,left.1,right.1] at h
  subst q
  have eq : meanBinary .Le (isBool p (operand a).ty) (.int x) (.int y) =
      .bool (decide (x ≤ y)) := by
    simp only [meanBinary,intOp,compared,Image.num,judged]
    congr 2
  rwa [eq] at h

theorem decideFields (ok : (do
    let x ← StatsConstructor.fieldAt v 1
    let y ← StatsConstructor.fieldAt v 0
    return decide (x ≤ y)) = some q) :
    ∃ x y, StatsConstructor.fieldAt v 1 = some x ∧
      StatsConstructor.fieldAt v 0 = some y ∧ decide (x ≤ y) = q := by
  cases h : StatsConstructor.fieldAt v 1 with
  | none => simp [h] at ok
  | some x =>
    cases k : StatsConstructor.fieldAt v 0 with
    | none => simp [h,k] at ok
    | some y => exact ⟨x,y,rfl,rfl,by simpa [h,k] using ok⟩

theorem localOrder (shape : Counter.invariant layout 2 e = true)
    (plain : Refinements.ordinary e ≠ true)
    (cur : w.cur 0 = image v) (read : Refinements.localRead v e = some q) :
    ReadsAs p m w (expression e) (.bool q) := by
  unfold Counter.invariant at shape
  split at shape <;> try contradiction
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp shape
  rw [Refinements.localRead,(Refinements.fieldAt l).1,(Refinements.fieldAt r).1] at read
  obtain ⟨x,y,h,k,ord⟩ := decideFields read
  exact comparison (viewLocal l cur (cell h h)) (viewLocal r cur (cell h k)) plain ord

theorem lifted (shape : StatsConstructor.resultField layout 2 j e = true) :
    StatsConstructor.liftedResult v e = StatsConstructor.fieldAt v j := by
  unfold StatsConstructor.resultField at shape
  split at shape <;> try contradiction
  obtain ⟨_,_,rfl,_⟩ := of_decide_eq_true shape
  rfl

theorem resultOrder (shape : StatsConstructor.resultOrder layout 2 c.prop = true)
    (plain : Refinements.ordinary c.prop ≠ true)
    (cur : w.result = image v) (read : StatsConstructor.satisfied v c = some q) :
    ReadsAs p m w (expression c.prop) (.bool q) := by
  unfold StatsConstructor.satisfied at read
  unfold StatsConstructor.resultOrder at shape
  generalize c.prop = e at *
  split at shape <;> try contradiction
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp shape
  simp only [lifted l,lifted r] at read
  obtain ⟨x,y,h,k,ord⟩ := decideFields read
  exact comparison (viewResult l cur (cell h h)) (viewResult r cur (cell h k)) plain ord

#print axioms comparison
#print axioms decideFields
#print axioms localOrder
#print axioms lifted
#print axioms resultOrder
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
