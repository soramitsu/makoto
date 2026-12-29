import DataErasedSafety
import DataPackage

/-! Package correctness on the original program. Every executable
    entry gets safety at every budget. Every total entry also returns
    given sufficient resources. Both facts hold for any oracle input. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem unfiltered (p : Program) : retain p (fun _ => true) = p := by
  simp [retain]

variable [Meaning] {p : Program} {bs : List UInt8} {rows : Rows}
    {level : Nat → Nat} {fuel : Nat}

theorem packageCorrect {rule : Calls.Rule} (law : Goal.Lawful rule)
    (ok : inspect rule p level fuel = some rows)
    (version : wide p = wide (table p)) (valid : All p rows) : Package.Correct p := by
  have h : Compatible p (table p) := ⟨rfl,version⟩
  refine fun i f code args input idx body good pre => ⟨fun b n => ?_,fun finite => ?_⟩
  · have chosen : (fun _ : Nat => true) i = true := rfl
    rcases originalSafe law (by rw [unfiltered]; exact ok) (by rw [unfiltered]; exact version)
        valid chosen idx body good pre b n input with ran | ⟨site,tick,hit,_⟩
    · exact .inl ran
    · exact .inr ⟨site,tick,hit⟩
  · have adm := admissible (keep := fun _ => true) good
    rw [unfiltered] at adm
    obtain ⟨d,t,ready⟩ := totalTable law ok ((h.all rows).mp valid) idx body finite adm
      ((h.pre f args).mp pre) input
    refine ⟨d,t,fun b depth steps n rank' => ?_⟩
    obtain ⟨out,ran,post⟩ := ready b depth steps n rank'
    exact ⟨out,ran,(h.post f args _ _).mpr post,Calls.ensured ran⟩

theorem correctBytes {rule : Calls.Rule} (law : Goal.Lawful rule)
    (ok : assemble rule bs (fun _ => true) level fuel = some (p,rows))
    (version : wide p = wide (table p)) (valid : All p rows) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [assemble,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,unfiltered] at ok
  obtain ⟨_,read,_,inspected,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,packageCorrect law inspected version valid⟩

theorem packageVerified (ok : verifyEntries bs (fun _ => true) level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [verifyEntries,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,unfiltered] at ok
  obtain ⟨⟨_,_⟩,made,_,same,_,proved,rfl,rfl⟩ := ok
  exact correctBytes (Calls.sureWithLend true) made same (Universal.allRows proved)

#print axioms packageCorrect
#print axioms correctBytes
#print axioms packageVerified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
