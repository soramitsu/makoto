import WindowsInvocationSound

/-! Compare complete lists including sites and binder metadata.
    Swapping branches, omitting a duplicate or moving a claim to a
    different return cannot pass on the strength of its truth alone. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def sameObligation (a b : Goal.Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Goal.Obligation.mk.injEq]
  infer_instance

def verify (bs : List UInt8) (q : Request) (grant refusal : List Goal.Obligation) :
    Option Report := do
  let _ : DecidableEq Goal.Obligation := sameObligation
  let a ← translate bs q
  guard (grant = a.grant ∧ refusal = a.refusal)
  guard (accepts q a)
  return a

variable {bs : List UInt8} {q : Request} {a : Report} {grant refusal : List Goal.Obligation}

theorem verified : verify bs q grant refusal = some a ↔
    translate bs q = some a ∧ grant = a.grant ∧ refusal = a.refusal ∧ Correct bs q a := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨a,ok,_,⟨rfl,rfl⟩,_,valid,rfl⟩
    exact ⟨ok,rfl,rfl,sound ok ((validity ok).mp valid)⟩
  rintro ⟨ok,rfl,rfl,good⟩
  exact ⟨a,ok,(),⟨rfl,rfl⟩,(),(validity ok).mpr ((equivalent ok).mpr good),rfl⟩

theorem orderedReturns (ok : verify bs q grant refusal = some a) :
    AllGoals a ∧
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
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
