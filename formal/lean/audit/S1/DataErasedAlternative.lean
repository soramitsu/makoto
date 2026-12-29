import DataErasedEvidence

/-! A different proof script for the same static projection can certify
    the original program. All declaration and contract checks apply to
    that projection. The conclusion concerns the unmodified runtime. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

variable [Meaning] {p q : Program} {rule : Calls.Rule} {rows : Rows}
    {level : Nat → Nat} {fuel : Nat}

theorem projectionCorrect (law : Goal.Lawful rule)
    (accepted : Calls.accepts rule (table p) = true)
    (settled : Covered (table p) fuel) (layered : Layered (table p) level)
    (version : wide p = wide (table p)) : Package.Correct p := by
  have h : Compatible p (table p) := ⟨rfl,version⟩
  intro i f code args input idx body good pre
  have adm := admissible (keep := fun _ => true) good
  rw [unfiltered] at adm
  have hp := (h.pre f args).mp pre
  constructor
  · intro b n
    have safe := safeCalls (b := b) (n := n) law accepted settled
      (tableIndex idx) (tableBody body) adm hp input
    have link := entry p i args b n input
    cases ran : Calls.enter (table p) i args b n input with
    | success out =>
      rw [ran] at safe
      obtain ⟨v,done,mem,val⟩ := actual link ran
      refine .inl ⟨v,done,(h.post f args _ _).mpr ?_,Calls.ensured done⟩
      rw [mem,val]
      exact safe
    | rejected why site tick =>
      rw [ran] at safe link
      have limit : why = .limit := safe
      subst why
      refine .inr ⟨site,tick,?_⟩
      generalize Calls.enter p i args b n input = d at link ⊢
      cases link
      rfl
  · intro finite
    obtain ⟨d,t,ready⟩ := totalStack law accepted settled layered
      (tableIndex idx) (tableBody body) finite adm hp input
    refine ⟨d,t,fun b depth steps n rank' => ?_⟩
    obtain ⟨out,ran,post⟩ := ready b depth steps n ((ranked (initial i code) b) ▸ rank')
    obtain ⟨v,done,mem,val⟩ := actual (entry p i args b n input) ran
    refine ⟨v,done,(h.post f args _ _).mpr ?_,Calls.ensured done⟩
    rw [mem,val]
    exact post

theorem alternative (law : Goal.Lawful rule) (proof : inspect rule q level fuel = some rows)
    (same : table q = table p) (version : wide p = wide (table p)) (valid : All p rows) :
    Package.Correct p := by
  have h : Compatible p (table p) := ⟨rfl,version⟩
  have checked := accepted proof
  have proved := coverage proof (by rw [same]; exact (h.all rows).mp valid)
  have levels := layers proof
  rw [same] at checked proved levels
  exact projectionCorrect law checked proved levels version

#print axioms projectionCorrect
#print axioms alternative
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
