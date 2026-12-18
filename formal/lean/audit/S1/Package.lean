import Defined
import Effects
import Stacks

/- Assemble the interpreted declarations, bodies, trait specifications
and scheduled entry points of one finite function table. -/
namespace Makoto.S1.Package

open Refinement Defined
variable {S V : Type}

structure Signature (S V : Type) where
  guards : Guards S V
  decl : Declaration S V
  traitSpec : Option (Declaration S V) := none

def Signature.api (sig : Signature S V) : Option (Method S V) :=
  sig.traitSpec.map fun d => ⟨sig.guards,d.contract,some sig.decl.contract⟩

def Signature.Matches (sig : Signature S V) (f : Function S V) :=
  (∀ s, f.pre s ↔ sig.decl.contract.pre sig.guards s) ∧
  (∀ s t v, f.post s t v ↔ sig.decl.contract.post sig.guards s t v)

/-- The table must account for every callable index. An omitted item
cannot be justified by lack of calls from the package entry. -/
structure Table (S V : Type) where
  program : Program S V
  ids : List Nat
  unique : ids.Nodup
  signature : Nat → Signature S V
  bound : ∀ i ∈ ids, (signature i).Matches (program.lookup i)
  closed : ∀ i s, (program.lookup i).pre s → i ∈ ids

def api (core : Table S V) (i : Nat) :=
  if i ∈ core.ids then (core.signature i).api else none

def clauses (sig : Signature S V) : List Prop :=
  Defined.generate sig.guards sig.decl ++
    (sig.traitSpec.toList.flatMap fun d => Defined.generate sig.guards d) ++
    (sig.api.toList.flatMap fun m => (Refinement.generate m).map (Goal.holds m))

def generate (core : Table S V) : List Prop :=
  core.ids.flatMap fun i => clauses (core.signature i) ++
    [∀ s, (core.program.lookup i).pre s → Forward.holds (Forward.generate core.program i s) s]

def AllGoals (core : Table S V) := Defined.Valid (generate core)

theorem inventory (core : Table S V) :
    AllGoals core ↔ (∀ i ∈ core.ids, Defined.Valid (clauses (core.signature i))) ∧
      Forward.AllGoals core.program := by
  unfold AllGoals generate Defined.Valid
  constructor
  · intro h
    constructor
    · intro i mem g hg
      exact h g (List.mem_flatMap.mpr ⟨i,mem,List.mem_append_left _ hg⟩)
    · intro i s pre
      exact h _ (List.mem_flatMap.mpr ⟨i,core.closed i s pre,
        List.mem_append_right _ List.mem_cons_self⟩) s pre
  · rintro ⟨decls,body⟩ g mem
    obtain ⟨i,hi,hg⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp hg with left | right
    · exact decls i hi g left
    · rw [List.mem_singleton.mp right]
      exact body i

structure Correct (core : Table S V) : Prop where
  declarations : ∀ i ∈ core.ids, Safe (core.signature i).guards (core.signature i).decl
  traits : ∀ i ∈ core.ids, ∀ d, (core.signature i).traitSpec = some d →
    Safe (core.signature i).guards d
  execution : S1.Correct core.program
  published : S1.Correct (publish core.program (api core))
  effects : ∀ {K A : Type} {view : Effects.View S K A} {d : Effects.Policy},
    Effects.Checked view d core.program → ∀ i s t x g,
    Run core.program (core.program.lookup i).body s t x g →
    Effects.Frame view s t ∧ Effects.Audit (d.allows i) (view.world s) (view.world t) ∧
      Effects.Trace (d.grant i) (view.world s) (view.world t)
  scheduled : ∀ [DecidableEq V] (driver : Stacks.Driver S V),
    Stacks.Compatible core.program driver → ∀ i s, (core.program.lookup i).pre s →
    Tasks.Correct (Stacks.machine core.program driver)
      (Stacks.spec core.program driver (Stacks.inputResult core.program i s))
      0 (Stacks.start core.program i s)

theorem sound {core : Table S V} (goals : AllGoals core) : Correct core := by
  obtain ⟨decls,body⟩ := (inventory core).mp goals
  have ok := Forward.sound body
  refine ⟨?_,?_,ok,Refinement.lift ok _ ?_,
    fun checked _ _ _ _ _ ran => Effects.confined checked ran,
    fun _ compat _ _ pre => Stacks.sound body compat pre⟩
  · intro i hi
    apply (Defined.valid_iff _ _).mp
    intro g hg
    exact decls i hi g (List.mem_append_left _ (List.mem_append_left _ hg))
  · intro i hi d eq
    apply (Defined.valid_iff _ _).mp
    intro g hg
    exact decls i hi g (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d,by simp [eq],hg⟩)))
  · intro i m hm
    unfold api at hm
    split at hm <;> try contradiction
    rename_i hi
    constructor
    · have bound := core.bound i hi
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp hm
      exact bound
    · intro g hg
      exact decls i hi _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨m,by simp [hm],List.mem_map_of_mem hg⟩))

end Makoto.S1.Package
