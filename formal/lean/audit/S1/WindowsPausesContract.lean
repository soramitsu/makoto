import WindowsPausesSelect

/-! Quantify directly over the admissible calls. This statement
    uses no enumeration of argument values. Only the finite prefix
    of each input stream that can be consumed matters. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan Tuple)
open Invocation (Request Report)
open Raw.Full.Goal

def EveryInput (k : Nat) (bs : List UInt8) (q : Request) (args : Tuple) : Prop :=
  ∀ i, ∃ a, translate k bs {q with args, input := i} = some a ∧ Invocation.AllGoals a

def Questions (k : Nat) (bs : List UInt8) (q : Request) (d : Plan) : Prop :=
  ∀ (m : Meaning), Follows d.core m → ∀ args, Static.Admissible d.core d.fn args →
    @Requires m d.core d.fn args → ∀ x ∈ Prefix.words (Prefix.limitFor q),
      ∃ a, translate k bs (request q args x) = some a ∧ Invocation.AllGoals a

def Contract (k : Nat) (bs : List UInt8) (q : Request) (d : Plan) : Prop :=
  ∀ (m : Meaning), Follows d.core m → ∀ args, Static.Admissible d.core d.fn args →
    @Requires m d.core d.fn args → ∀ i : Calls.Oracle,
      ∃ a, translate k bs {q with args, input := i} = some a ∧
        a.core = d.core ∧ a.entry = d.entry ∧ a.no.caller = d.fn ∧ a.table = d.table ∧
        Correct k bs {q with args, input := i} a ∧
        @Promises m d.core d.fn args a.yes.parent.memory.live.store a.yes.parent.value ∧
        @Promises m d.core d.fn args a.no.out.memory.live.store a.no.out.value

variable {bs : List UInt8} {q : Request} {d : Plan} {k depth limit : Nat} {a : Report}

theorem caller (ready : Domain.Ready bs depth d) (ok : translate k bs q = some a) :
    a.core = d.core ∧ a.entry = d.entry ∧ a.no.caller = d.fn ∧ a.table = d.table := by
  have gen := reconstructed ok
  obtain ⟨_,_,call,_⟩ := evaluated gen.ran
  obtain ⟨table,_,fn⟩ := ready
  obtain ⟨p,pair⟩ := Prod.mk.inj (Option.some.inj (gen.table.symm.trans table))
  obtain ⟨j,rows⟩ := Prod.mk.inj pair
  rw [p,j] at call
  exact ⟨p,j,Option.some.inj (call.symm.trans fn),rows⟩

theorem allCalls (ready : Domain.Ready bs q.depth d)
    (goals : Questions k bs q d) : Contract k bs q d := by
  intro m facts args legal req i
  obtain ⟨x,mem,same⟩ := Prefix.represents (Prefix.limitFor q) i
  obtain ⟨a,t,valid⟩ := goals m facts args legal req x mem
  have atRow := (readyRow (q := request q args x) ready).trans t
  obtain ⟨n,used,le⟩ := bound atRow
  obtain ⟨u,again,_,_,accept⟩ := rowInput atRow used (i := i)
    (fun j lt => same _ (Nat.lt_of_lt_of_le lt le))
  have ran : translate k bs {q with args, input := i} = some u :=
    (readyRow (q := {q with args, input := i}) ready).symm.trans again
  have good := sound ran ((validity ran).mp (accept.trans ((validity t).mpr valid)))
  obtain ⟨p,j,f,rows⟩ := caller ready ran
  have h := good.posts m (p.symm ▸ facts)
  rw [p,f] at h
  exact ⟨u,ran,p,j,f,rows,good,h⟩

theorem necessary (good : Contract k bs q d) : Questions k bs q d := by
  intro m facts args legal req x _
  obtain ⟨a,t,_,_,_,_,c,_⟩ := good m facts args legal req (Prefix.oracle x)
  exact ⟨a,t,(equivalent t).mpr c⟩

theorem decoded (ready : Domain.Ready bs q.depth d) :
    (∀ p, Raw.Represents bs p ↔ p = d.core) ∧
    d.core.entry = some d.entry ∧ d.core.fns[d.entry]? = some d.fn ∧
    (∃ m, Follows d.core m) ∧ (Questions k bs q d ↔ Contract k bs q d) := by
  obtain ⟨unique,root,_,model,_⟩ := Invocation.ordinaryChecked ready.1
  exact ⟨unique,root,ready.2.2,model,allCalls ready,necessary⟩

theorem finiteCalls (ok : Domain.prepare bs q.depth limit = some d) :
    (∀ args ∈ d.inputs, EveryInput k bs q args) ↔ Contract k bs q d := by
  have all := (Domain.inputsExact ok).2.2.2
  constructor
  · intro inputs
    apply allCalls (Domain.ready ok)
    intro m _ args legal req x _
    exact inputs args ((all m args).mpr ⟨legal,req⟩) (Prefix.oracle x)
  obtain ⟨m,facts⟩ := Domain.hasModel ok
  intro good args inside i
  obtain ⟨legal,req⟩ := (all m args).mp inside
  obtain ⟨a,t,_,_,_,_,c,_⟩ := good m facts args legal req i
  exact ⟨a,t,(equivalent t).mpr c⟩

#print axioms caller
#print axioms allCalls
#print axioms necessary
#print axioms decoded
#print axioms finiteCalls
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
