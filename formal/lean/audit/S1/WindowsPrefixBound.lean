import WindowsPrefixReturn
import WindowsPrefixFuel

/-! Every completed invocation yields a finite input count. Worker
    and continuation share the granted path's input, but the fallback
    starts at the beginning and uses its own budget. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p q : Schema.Program} {entry fid deniedFuel : Nat} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes}
    {r : JoinResults} {no : Invocation.Denial}

theorem grantBound {f : Func}
    (ok : yieldAt p entry b args input sizes = some (q,fid,f,r)) :
    ∃ n, grantedCount p entry b args input r = some n ∧ n ≤ sizes.workerFuel + sizes.afterFuel := by
  simp only [yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,g,atFn,cfg,init,store,prep,_,_,tr,read,_,_,_,_,_,_,_,_,_,_,_,_,result,done,
    _,_,_,_,_,rfl⟩ := ok
  obtain ⟨worker,parent⟩ := closed done
  simp only [grantedCount,atFn,init,prep,read,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  exact ⟨_,rfl,Nat.add_le_add (enterBound worker) (driveBound parent)⟩

theorem readBound
    (ok : Invocation.continuations b args input deniedFuel (yieldAt p entry b args input sizes) =
      some (q,fid,r,no)) :
    ∃ n, count p entry b args input r no = some n ∧
      n ≤ max (sizes.workerFuel + sizes.afterFuel) deniedFuel := by
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨q',j,g,result,ran,f,_,_,_,_,_,refusal,bad,_,_,rfl,rfl⟩ := ok
  obtain ⟨yes,computed,bound⟩ := grantBound ran
  have fallback : deniedReads p b refusal ≤ deniedFuel := by
    rw [(Stdin.yieldAtSource ran).1]
    exact driveBound (Declined.verified bad).2.2
  refine ⟨max yes (deniedReads p b refusal),?_,by omega⟩
  simp only [count,computed,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

#print axioms grantBound
#print axioms readBound
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
