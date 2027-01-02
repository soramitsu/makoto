import WindowsStdinYield

/-! Replay the granted and refused continuations on a single replacement
    input stream. Both results still come from the same decoded program. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p q : Schema.Program} {entry fid deniedFuel : Nat} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes}
    {r : JoinResults} {no : Invocation.Denial}

theorem continuationsInput (shut : quiet p = true)
    (ok : Invocation.continuations b args input deniedFuel (yieldAt p entry b args input sizes) =
      some (q,fid,r,no)) (i : Calls.Oracle) :
    Invocation.continuations b args i deniedFuel (yieldAt p entry b args i sizes) =
      some (q,fid,resultInput r i,receiptInput no i) := by
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok ⊢
  obtain ⟨q',j,g,result,ran,f,fn,cfg,init,store,prep,refusal,bad,prog,idx,rfl,rfl⟩ := ok
  have same : quiet q' = true := (yieldAtSource ran).1 ▸ shut
  exact ⟨q',j,g,resultInput result i,yieldAtInput shut ran i,f,fn,cfg,init,store,prep,
    receiptInput refusal i,declinedInput same bad i,prog,idx,rfl,rfl⟩

#print axioms continuationsInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
