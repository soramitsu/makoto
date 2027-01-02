import WindowsPausesGenerate

/-! The promises are read from the decoded caller, even on refusal.
    The admitted path includes the typed join, worker accounting,
    rollback, and complete scheduler coverage at both cursors. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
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

structure Correct (k : Nat) (bs : List UInt8) (q : Request) (a : Report) : Prop where
  unique : ∀ u, Raw.Represents bs u ↔ u = a.core
  root : a.core.entry = some a.entry
  called : a.core.fns[a.entry]? = some a.no.caller
  nonempty : a.no.caller.ensures ≠ []
  model : ∃ m, Follows a.core m
  ordinaryRows : Exact a.core a.entry a.table
  ordinaryValid : Carriers.Live.Complete a.core a.table
  pending : Generated.remaining a.core = some [a.entry]
  success : Granted k q a.core a.entry a.yes
  runs : Runs k a.core a.entry q.budget q.codes q.fuel a.yes a.no
  rollback : ∀ seed code, Recovery a.core a.entry q.budget seed code [] 0 a.no
  posts : ∀ m, Follows a.core m →
    @Promises m a.core a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value ∧
    @Promises m a.core a.no.caller q.args a.no.out.memory.live.store a.no.out.value

variable {k : Nat} {bs : List UInt8} {q : Request} {a : Report}

theorem pairValidity
    (table : verifyTable bs = some (a.core,a.entry,a.table))
    (yes : questions a.core a.entry a.no.caller q.args a.yes.parent = some a.grant)
    (no : questions a.core a.entry a.no.caller q.args a.no.out = some a.refusal) :
    Invocation.accepts q a = true ↔ Invocation.AllGoals a := by
  obtain ⟨_,_,yes,_⟩ := originalRows yes
  obtain ⟨_,_,no,_⟩ := originalRows no
  obtain ⟨_,_,_,⟨model,facts⟩,base,_⟩ := ordinaryChecked table
  rw [Invocation.accepts,Bool.and_eq_true]
  constructor
  · rintro ⟨one,two⟩
    refine ⟨base,?_⟩
    intro m _ g mem
    letI : Meaning := m
    rcases List.mem_append.mp mem with left|right
    · exact (exactValidity yes).mp one g left
    · exact (exactValidity no).mp two g right
  rintro ⟨_,all⟩
  letI : Meaning := model
  exact ⟨(exactValidity yes).mpr (fun g h => all model facts g (List.mem_append_left _ h)),
    (exactValidity no).mpr (fun g h => all model facts g (List.mem_append_right _ h))⟩

theorem pairPromises
    (yes : questions a.core a.entry a.no.caller q.args a.yes.parent = some a.grant)
    (no : questions a.core a.entry a.no.caller q.args a.no.out = some a.refusal)
    [Meaning]
    (one : Promises a.core a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value)
    (two : Promises a.core a.no.caller q.args a.no.out.memory.live.store a.no.out.value) :
    Invocation.accepts q a = true := by
  obtain ⟨_,_,grant,_⟩ := originalRows yes
  obtain ⟨_,_,deny,_⟩ := originalRows no
  exact Bool.and_eq_true_iff.mpr ⟨(exactPromises grant).mpr one,(exactPromises deny).mpr two⟩

theorem validity (ok : translate k bs q = some a) : Invocation.accepts q a = true ↔ Invocation.AllGoals a := by
  have checked := reconstructed ok
  exact Pauses.pairValidity (a := a) (q := q) checked.table checked.granted checked.refused

theorem sound (ok : translate k bs q = some a) (goals : Invocation.AllGoals a) : Correct k bs q a := by
  have checked := reconstructed ok
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ((validity ok).mpr goals)
  obtain ⟨unique,root,called,rollback⟩ := evaluated checked.ran
  obtain ⟨_,_,pending,model,_,base,side⟩ := ordinaryChecked checked.table
  letI : Meaning := model.choose
  refine ⟨unique,root,called,(Post.promised one).1,model,side,base,pending,
    granted checked.ran,
    allRuns checked.scan checked.cover checked.observedAll,rollback,?_⟩
  intro m _
  letI : Meaning := m
  exact ⟨(Post.promised one).2,(Post.promised two).2⟩

theorem equivalent (ok : translate k bs q = some a) : Invocation.AllGoals a ↔ Correct k bs q a := by
  refine ⟨sound ok,fun good => (validity ok).mp ?_⟩
  obtain ⟨m,facts⟩ := good.model
  letI : Meaning := m
  obtain ⟨one,two⟩ := good.posts m facts
  have checked := reconstructed ok
  exact Pauses.pairPromises (a := a) (q := q) checked.granted checked.refused one two

#print axioms pairValidity
#print axioms pairPromises
#print axioms validity
#print axioms sound
#print axioms equivalent

end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
