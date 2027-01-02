import WindowsPrefixLimit

/-! Quantify over the actual admissibility and contract premises.
    Neither the statement nor the proof needs a list of arguments.
    Fuel gives a sufficient word length independently of the run. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan)
open Invocation (Request translate)

def Questions (bs : List UInt8) (q : Request) (k : Plan) (width : Nat) : Prop :=
  ∀ (m : Meaning), Follows k.core m → ∀ args, Static.Admissible k.core k.fn args →
    @Requires m k.core k.fn args → ∀ xs ∈ words width,
      ∃ a, translate bs {requestAt q xs with args := args} = some a ∧ Invocation.AllGoals a

variable {bs : List UInt8} {q : Request} {k : Plan} {width : Nat}

theorem allCalls (ready : Domain.Ready bs q.depth k) (large : limitFor q ≤ width)
    (goals : Questions bs q k width) : Domain.Correct bs q k := by
  intro m facts args legal req i
  obtain ⟨xs,mem,same⟩ := represents width i
  obtain ⟨a,t,valid⟩ := goals m facts args legal req xs mem
  have short : Agree (limitFor (requestAt q xs)) (requestAt q xs).input i :=
    fun j lt => same j (Nat.lt_of_lt_of_le lt large)
  obtain ⟨u,hit,_,_,good⟩ := changeStream (q := requestAt q xs) (args := args) ready t valid short
  obtain ⟨p,j,f,r⟩ := Domain.readySource ready hit
  have h := good.posts m (p.symm ▸ facts)
  rw [p,f] at h
  exact ⟨u,hit,p,j,f,r,good,h⟩

theorem questions (good : Domain.Correct bs q k) : Questions bs q k width := by
  intro m facts args legal req xs _
  obtain ⟨a,t,_,_,_,_,c,_⟩ := good m facts args legal req (oracle xs)
  exact ⟨a,t,(Invocation.equivalent t).mpr c⟩

theorem decoded (ready : Domain.Ready bs q.depth k) :
    (∀ p, Raw.Represents bs p ↔ p = k.core) ∧
    k.core.entry = some k.entry ∧ k.core.fns[k.entry]? = some k.fn ∧
    (∃ m, Follows k.core m) ∧
    (Questions bs q k (limitFor q) ↔ Domain.Correct bs q k) := by
  obtain ⟨unique,root,_,model,_⟩ := Invocation.ordinaryChecked ready.1
  exact ⟨unique,root,ready.2.2,model,allCalls ready (Nat.le_refl _),questions⟩

theorem finiteCalls {limit : Nat} (ok : Domain.prepare bs q.depth limit = some k) :
    AllGoals bs q k width ↔ Questions bs q k width := by
  have all := (Domain.inputsExact ok).2.2.2
  constructor
  · intro g m _ args legal req xs mem
    exact g xs mem args ((all m args).mpr ⟨legal,req⟩)
  obtain ⟨m,facts⟩ := Domain.hasModel ok
  intro g xs mem args inside
  obtain ⟨legal,req⟩ := (all m args).mp inside
  exact g m facts args legal req xs mem

#print axioms allCalls
#print axioms questions
#print axioms decoded
#print axioms finiteCalls
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
