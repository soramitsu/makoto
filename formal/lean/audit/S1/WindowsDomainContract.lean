import WindowsDomainInput

/-! The obligations mention only the stream used for generation.
    The conclusion quantifies over every ordinary input stream, as
    well as every admissible call satisfying the original preconditions. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation Raw.Full.Goal

def AllGoals (bs : List UInt8) (q : Request) (k : Plan) : Prop :=
  ∀ xs ∈ k.inputs, ∃ a, translate bs {q with args := xs} = some a ∧ Invocation.AllGoals a

def Correct (bs : List UInt8) (q : Request) (k : Plan) : Prop :=
  ∀ (m : Meaning), Follows k.core m → ∀ xs, Static.Admissible k.core k.fn xs →
    @Requires m k.core k.fn xs → ∀ i : Calls.Oracle,
    ∃ a, translate bs {q with args := xs, input := i} = some a ∧
      a.core = k.core ∧ a.entry = k.entry ∧ a.no.caller = k.fn ∧ a.table = k.table ∧
      Invocation.Correct bs {q with args := xs, input := i} a ∧
      @Promises m k.core k.fn xs a.yes.parent.memory.live.store a.yes.parent.value ∧
      @Promises m k.core k.fn xs a.no.out.memory.live.store a.no.out.value

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan} {a : Report}

theorem generatedAll (built : prepare bs q.depth limit = some k) :
    check bs q limit = some k ↔ AllGoals bs q k := by
  constructor
  · intro ok xs mem
    obtain ⟨h,g⟩ := ((inputsExact built).2.2.2 xs).mp mem
    obtain ⟨a,t,c⟩ := (checked.mp ok).2 xs h g
    exact ⟨a,t,(Invocation.equivalent t).mpr c⟩
  intro all
  refine checked.mpr ⟨built,?_⟩
  intro xs h g
  obtain ⟨a,t,valid⟩ := all xs (((inputsExact built).2.2.2 xs).mpr ⟨h,g⟩)
  exact ⟨a,t,Invocation.sound t valid⟩

theorem sameSource {r : Request} (built : prepare bs q.depth limit = some k)
    (t : translate bs r = some a) :
    a.core = k.core ∧ a.entry = k.entry ∧ a.no.caller = k.fn ∧ a.table = k.table := by
  have gen := reconstructed t
  obtain ⟨_,_,call,_⟩ := evaluated gen.ran
  obtain ⟨checkedTable,_,fn,_⟩ := prepared built
  obtain ⟨p,pair⟩ := Prod.mk.inj (Option.some.inj (gen.table.symm.trans checkedTable))
  obtain ⟨j,rows⟩ := Prod.mk.inj pair
  rw [p,j] at call
  exact ⟨p,j,Option.some.inj (call.symm.trans fn),rows⟩

theorem sound (built : prepare bs q.depth limit = some k) (shut : Stdin.quiet k.core = true)
    (goals : AllGoals bs q k) : Correct bs q k := by
  have ok := (generatedAll built).mpr goals
  intro m facts xs adm req i
  have again := (checkInput shut i).mpr ok
  obtain ⟨a,t,c⟩ := (checked.mp again).2 xs adm req.1
  obtain ⟨p,j,f,r⟩ := sameSource built t
  have h := c.posts m (p.symm ▸ facts)
  rw [p,f] at h
  exact ⟨a,t,p,j,f,r,c,h⟩

theorem complete (built : prepare bs q.depth limit = some k) (good : Correct bs q k) :
    AllGoals bs q k := by
  obtain ⟨base,_,_,enum⟩ := prepared built
  obtain ⟨_,_,_,⟨m,facts⟩,_⟩ := ordinaryChecked base
  have empty := (enumeratedSize enum).2.1
  intro xs mem
  obtain ⟨adm,ranges⟩ := ((inputsExact built).2.2.2 xs).mp mem
  have req : @Requires m k.core k.fn xs := ⟨ranges,by simp [empty]⟩
  obtain ⟨a,t,_,_,_,_,good,_⟩ := good m facts xs adm req q.input
  exact ⟨a,t,(Invocation.equivalent t).mpr good⟩

theorem equivalent (built : prepare bs q.depth limit = some k) (shut : Stdin.quiet k.core = true) :
    AllGoals bs q k ↔ Correct bs q k := ⟨sound built shut,complete built⟩

#print axioms generatedAll
#print axioms sameSource
#print axioms sound
#print axioms complete
#print axioms equivalent
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
