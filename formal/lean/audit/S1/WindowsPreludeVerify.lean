import WindowsPreludeSound

/-! Compare every obligation with its reconstructed counterpart,
    including binder order and the location of each return. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Report Request AllGoals accepts sameObligation siteOf AtEach env originalRows)

def verify (k : Nat) (bs : List UInt8) (q : Request) (grant refusal : List Goal.Obligation) :
    Option (Tape × Report) := do
  let _ : DecidableEq Goal.Obligation := sameObligation
  let (early,a) ← translate k bs q
  guard (grant = a.grant ∧ refusal = a.refusal)
  guard (Invocation.accepts q a)
  return (early,a)

variable {k : Nat} {bs : List UInt8} {q : Request} {early : Tape} {a : Report} {grant refusal : List Goal.Obligation}

theorem verified : verify k bs q grant refusal = some (early,a) ↔
    translate k bs q = some (early,a) ∧ grant = a.grant ∧ refusal = a.refusal ∧ Correct k bs q early a := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨early,a,ok,_,⟨rfl,rfl⟩,_,valid,rfl,rfl⟩
    exact ⟨ok,rfl,rfl,sound ok ((validity ok).mp valid)⟩
  rintro ⟨ok,rfl,rfl,good⟩
  exact ⟨early,a,ok,(),⟨rfl,rfl⟩,(),(validity ok).mpr ((equivalent ok).mpr good),rfl,rfl⟩

theorem orderedReturns (ok : verify k bs q grant refusal = some (early,a)) :
    Invocation.AllGoals a ∧
    ∃ first second, siteOf a.entry a.yes.parent.state = some first ∧
      siteOf a.entry a.no.out.state = some second ∧
      grant.length = a.no.caller.ensures.length ∧ refusal.length = a.no.caller.ensures.length ∧
      AtEach a.core (env a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value)
        first a.no.caller.ensures grant ∧
      AtEach a.core (env a.no.caller q.args a.no.out.memory.live.store a.no.out.value)
        second a.no.caller.ensures refusal := by
  obtain ⟨built,rfl,rfl,good⟩ := verified.mp ok
  have h := reconstructed built
  obtain ⟨first,g,_,_,x,one⟩ := originalRows h.granted
  obtain ⟨second,r,_,_,y,two⟩ := originalRows h.refused
  exact ⟨(equivalent built).mpr good,first,second,g,r,x,y,one,two⟩

#print axioms verified
#print axioms orderedReturns

end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
