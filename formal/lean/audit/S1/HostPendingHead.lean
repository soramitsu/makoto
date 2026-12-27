import HostPending

/-! Split a checked head statement from its continuation. On normal
    completion, lift the entry valuation and retain the remaining goals. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false

theorem Pending.headStep [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value}
    {x : Schema.Stmt} {tail : Block} {s : Store} {R : Store → Prop}
    (left : Pending p f args (x::tail) s R) :
    ∃ entry n vers σ o ρ ℓ,
      HostQuestions.stmt p f entry none x n vers σ = some o ∧
      Sound p true o.goals ∧ Holds p f ℓ ρ σ s ∧ Base p entry (Goal.inputs args) n ρ n ∧
      (∀ τ, o.next = some τ → ∀ t ρ', Agree n ρ ρ' → Holds p f ℓ ρ' τ t →
        Pending p f args tail t R) := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,gen,sound,model,base,done⟩ := left
  rw [HostQuestions.block] at gen
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at gen
  obtain ⟨first,step,next⟩ := gen
  refine ⟨_,_,_,_,_,ρ,ℓ,step,?_⟩
  cases eq : first.next <;> rw [eq] at next
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next
    obtain ⟨_,_,rfl⟩ := next
    exact ⟨sound,model,base,fun _ bad => by contradiction⟩
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next
    obtain ⟨last,generated,rfl⟩ := next
    refine ⟨sound.left,model,base,?_⟩
    intro τ atNext t ρ' same holds
    cases atNext
    have le := Nat.le_add_right n first.used
    refine ⟨_,_,_,_,_,_,_,generated,sound.right,holds,base.move same le,?_⟩
    intro υ atEnd u ρ'' later final
    exact done υ atEnd u ρ'' (same.trans (later.less le)) final

#print axioms Pending.headStep
end Makoto.S1.HostLive.StaticFlow.Wrapper
