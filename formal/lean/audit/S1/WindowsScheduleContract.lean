import WindowsScheduleTyped

/-! Recover the unique decoded program and its entry and interpret
    the caller's original clauses on the checked return and store. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}

theorem yieldContract [Goal.Meaning]
    (ok : verifyYield bs depth b args input sizes = some (p,entry,result)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    Registry.check bs depth entry = some p ∧
    ∃ f, p.fns[entry]? = some f ∧ f.ensures ≠ [] ∧
      Goal.Promises p f args result.parent.memory.live.store result.parent.value := by
  simp only [verifyYield,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,entry,f,result,exec,_,post,rfl,rfl,rfl⟩ := ok
  simp only [executeYield,yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at exec
  obtain ⟨p,dec,entry,root,_,good,_,_,f,atFn,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    result,_,_,_,rfl,rfl,rfl,rfl⟩ := exec
  refine ⟨Raw.uniqueAt dec,root,?_,f,atFn,Post.promised post⟩
  simp only [Registry.check,dec,Option.bind_eq_bind,Option.bind_some,good]
  rfl

#print axioms yieldContract
end Makoto.S1.Cooperative.Network.Typed.Fork
