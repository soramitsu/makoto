import WindowsPreludeChoices

/-! The number of ordinary prefix decisions and the number of yields
    can both depend on the input. Neither is fixed in the source
    implication. Each pair of returns still comes from the same fork. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan)
open Invocation (Request)
open Raw.Full.Goal

def AllGoals (bs : List UInt8) (q : Request) (d : Plan) : Prop :=
  ∀ (m : Meaning), Follows d.core m → ∀ args, Static.Admissible d.core d.fn args →
    @Requires m d.core d.fn args → ∀ x ∈ Prefix.words (limit q),
      ∃ n k early a, translate k bs (call q args (Prefix.oracle x) n) = some (early,a) ∧
        Invocation.AllGoals a

def Contract (bs : List UInt8) (q : Request) (d : Plan) : Prop :=
  ∀ (m : Meaning), Follows d.core m → ∀ args, Static.Admissible d.core d.fn args →
    @Requires m d.core d.fn args → ∀ i : Calls.Oracle,
      ∃ n ≤ q.fuel, ∃ k < q.budget.steps, ∃ early a,
        translate k bs (call q args i n) = some (early,a) ∧
        a.core = d.core ∧ a.entry = d.entry ∧ a.no.caller = d.fn ∧ a.table = d.table ∧
        Correct k bs (call q args i n) early a ∧
        @Promises m d.core d.fn args a.yes.parent.memory.live.store a.yes.parent.value ∧
        @Promises m d.core d.fn args a.no.out.memory.live.store a.no.out.value

variable {bs : List UInt8} {q : Request} {d : Plan}

theorem allCalls (ready : Domain.Ready bs q.depth d) (goals : AllGoals bs q d) :
    Contract bs q d := by
  intro m facts args legal req i
  obtain ⟨x,inside,same⟩ := Prefix.represents (limit q) i
  obtain ⟨n,k,early,a,t,valid⟩ := goals m facts args legal req x inside
  obtain ⟨le,lt,v,hit,_⟩ := covered (q := q) (i := i) t valid same
  obtain ⟨ran,_,_,good⟩ := verified.mp hit
  obtain ⟨p,j,f,rows⟩ := source ready ran
  have h := good.posts m (p.symm ▸ facts)
  rw [p,f] at h
  exact ⟨n,le,k,lt,early,v,ran,p,j,f,rows,good,h⟩

theorem necessary (good : Contract bs q d) : AllGoals bs q d := by
  intro m facts args legal req x _
  obtain ⟨n,_,k,_,early,a,t,_,_,_,_,c,_⟩ := good m facts args legal req (Prefix.oracle x)
  exact ⟨n,k,early,a,t,(equivalent t).mpr c⟩

theorem decoded (ready : Domain.Ready bs q.depth d) :
    (∀ p, Raw.Represents bs p ↔ p = d.core) ∧
    d.core.entry = some d.entry ∧ d.core.fns[d.entry]? = some d.fn ∧
    (∃ m, Follows d.core m) ∧ (AllGoals bs q d ↔ Contract bs q d) := by
  obtain ⟨unique,root,_,model,_⟩ := Invocation.ordinaryChecked ready.1
  exact ⟨unique,root,ready.2.2,model,allCalls ready,necessary⟩

#print axioms allCalls
#print axioms necessary
#print axioms decoded
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
