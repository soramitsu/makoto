import WindowsScheduleContract

/-! An empty handle selects the recovery arm before the successful
    branch's yield. Replay the same decoded entry and input and check
    the caller's original clauses on this return as well. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def verifyRecovery (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) (deniedFuel : Nat) :
    Option (Schema.Program × Nat × JoinResults × Declined.Receipt Raw.Window) := do
  let (p,entry,result) ← verifyYield bs depth b args input sizes
  let f ← p.fns[entry]?
  let cfg ← Raw.beginAt Raw.machine p entry
  let store ← Calls.prepare p f args
  let s := Calls.boot f entry store b input
  let r ← Declined.check Raw.machine p b (solo 0 cfg) s false 0 deniedFuel
  guard (Post.clauses p f args r.out.memory.live.store r.out.value)
  return (p,entry,result,r)

variable {bs : List UInt8} {depth entry deniedFuel : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}
    {r : Declined.Receipt Raw.Window}

theorem yieldRecovery [Goal.Meaning]
    (ok : verifyRecovery bs depth b args input sizes deniedFuel = some (p,entry,result,r)) :
    verifyYield bs depth b args input sizes = some (p,entry,result) ∧
    p.fns[entry]? = some r.caller ∧
    Goal.Promises p r.caller args r.out.memory.live.store r.out.value ∧
    ∀ seed code, Recovery p entry b seed code [] 0 r := by
  simp only [verifyRecovery,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,entry,result,yes,f,fn,cfg,init,store,_,r,decline,_,post,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨current,path,_⟩ := Declined.verified decline
  change p.fns[entry]? = some r.caller at current
  cases Option.some.inj (fn.symm.trans current)
  have site : cfg = r.start := Option.some.inj path.atFork
  subst cfg
  exact ⟨yes,current,(Post.promised post).2,fun seed code =>
    recovery (code := code) (early := []) (Typed.start seed init) decline⟩

#print axioms yieldRecovery
end Makoto.S1.Cooperative.Network.Typed.Fork
