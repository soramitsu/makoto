import WindowsPreludeGenerate

/-! Use the original arguments in old expressions on both outcomes.
    The worker and fallback start from the same transfer after the
    checked prefix, including the changes to the caller store. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

open Invocation (Request Report Denial Final verifyTable questions ordinaryChecked originalRows)

open Invocation (exactValidity exactPromises Exact)

structure Correct (k : Nat) (bs : List UInt8) (q : Request) (early : Tape) (a : Report) : Prop where
  unique : ∀ u, Raw.Represents bs u ↔ u = a.core
  root : a.core.entry = some a.entry
  called : a.core.fns[a.entry]? = some a.no.caller
  nonempty : a.no.caller.ensures ≠ []
  model : ∃ m, Follows a.core m
  ordinaryRows : Exact a.core a.entry a.table
  ordinaryValid : Carriers.Live.Complete a.core a.table
  pending : Generated.remaining a.core = some [a.entry]
  transfer : ∃ s, GrantedAt k q a.core a.entry early a.yes a.no.caller a.no.start s a.no.capture ∧
    Declined.check Raw.machine a.core q.budget (solo 0 a.no.start) s false 0 q.deniedFuel = some a.no
  runs : Runs k early a.core a.entry q.budget q.codes q.fuel a.yes a.no
  rollback : ∀ seed code, Recovery a.core a.entry q.budget seed code early 0 a.no
  posts : ∀ m, Follows a.core m →
    @Promises m a.core a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value ∧
    @Promises m a.core a.no.caller q.args a.no.out.memory.live.store a.no.out.value

variable {k : Nat} {bs : List UInt8} {q : Request} {early : Tape} {a : Report}

theorem validity (ok : translate k bs q = some (early,a)) : Invocation.accepts q a = true ↔ Invocation.AllGoals a := by
  have checked := reconstructed ok
  exact Pauses.pairValidity (a := a) (q := q) checked.table checked.granted checked.refused

theorem sound (ok : translate k bs q = some (early,a)) (goals : Invocation.AllGoals a) : Correct k bs q early a := by
  have checked := reconstructed ok
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ((validity ok).mpr goals)
  obtain ⟨unique,root,called,rollback⟩ := evaluated checked.ran
  obtain ⟨_,_,pending,model,_,base,side⟩ := ordinaryChecked checked.table
  letI : Meaning := model.choose
  refine ⟨unique,root,called,(Post.promised one).1,model,side,base,pending,
    shared checked.ran,
    allRuns checked.scan checked.cover checked.observedAll,rollback,?_⟩
  intro m _
  letI : Meaning := m
  exact ⟨(Post.promised one).2,(Post.promised two).2⟩

theorem equivalent (ok : translate k bs q = some (early,a)) : Invocation.AllGoals a ↔ Correct k bs q early a := by
  refine ⟨sound ok,fun good => (validity ok).mp ?_⟩
  obtain ⟨m,facts⟩ := good.model
  letI : Meaning := m
  obtain ⟨one,two⟩ := good.posts m facts
  have checked := reconstructed ok
  exact Pauses.pairPromises (a := a) (q := q) checked.granted checked.refused one two

#print axioms validity
#print axioms sound
#print axioms equivalent

end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
