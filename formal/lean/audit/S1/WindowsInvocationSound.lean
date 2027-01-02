import WindowsInvocationGenerate

/-! For the admitted task shape, validity of the two lists of
    public return obligations is equivalent to the two original
    postconditions. The statements concern the supplied invocation.
    The ordinary obligations still quantify over their full domains. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

def AllGoals (a : Report) : Prop :=
  Generated.AllGoals a.core a.table ∧
    ∀ m, Follows a.core m → ∀ g ∈ a.grant ++ a.refusal, @Obligation.Valid m a.core g

def accepts (q : Request) (a : Report) : Bool :=
  Post.clauses a.core a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value &&
  Post.clauses a.core a.no.caller q.args a.no.out.memory.live.store a.no.out.value

structure Correct (bs : List UInt8) (q : Request) (a : Report) : Prop where
  unique : ∀ u, Raw.Represents bs u ↔ u = a.core
  root : a.core.entry = some a.entry
  called : a.core.fns[a.entry]? = some a.no.caller
  nonempty : a.no.caller.ensures ≠ []
  model : ∃ m, Follows a.core m
  ordinaryRows : Exact a.core a.entry a.table
  ordinaryValid : Carriers.Live.Complete a.core a.table
  pending : Generated.remaining a.core = some [a.entry]
  runs : Runs a.core a.entry q.budget q.codes q.fuel a.yes a.no
  rollback : ∀ seed code, Recovery a.core a.entry q.budget seed code [] 0 a.no
  posts : ∀ m, Follows a.core m →
    @Promises m a.core a.no.caller q.args a.yes.parent.memory.live.store a.yes.parent.value ∧
    @Promises m a.core a.no.caller q.args a.no.out.memory.live.store a.no.out.value

variable {bs : List UInt8} {q : Request} {a : Report}

theorem validity (ok : translate bs q = some a) : accepts q a = true ↔ AllGoals a := by
  have checked := reconstructed ok
  obtain ⟨_,_,yes,_⟩ := originalRows checked.granted
  obtain ⟨_,_,no,_⟩ := originalRows checked.refused
  obtain ⟨_,_,_,⟨model,facts⟩,base,_⟩ := ordinaryChecked checked.table
  rw [accepts,Bool.and_eq_true]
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

theorem sound (ok : translate bs q = some a) (goals : AllGoals a) : Correct bs q a := by
  have checked := reconstructed ok
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ((validity ok).mpr goals)
  obtain ⟨unique,root,called,next⟩ := evaluated checked.ran
  obtain ⟨_,_,pending,model,_,base,side⟩ := ordinaryChecked checked.table
  letI : Meaning := model.choose
  obtain ⟨_,_,_,rollback⟩ := yieldRecovery (next one two)
  refine ⟨unique,root,called,(Post.promised one).1,model,side,base,pending,
    allRuns checked.scan checked.cover checked.observedAll,rollback,?_⟩
  intro m _
  letI : Meaning := m
  exact ⟨(Post.promised one).2,(Post.promised two).2⟩

theorem equivalent (ok : translate bs q = some a) : AllGoals a ↔ Correct bs q a := by
  refine ⟨sound ok,fun good => (validity ok).mp ?_⟩
  obtain ⟨m,facts⟩ := good.model
  letI : Meaning := m
  obtain ⟨one,two⟩ := good.posts m facts
  have checked := reconstructed ok
  obtain ⟨_,_,yes,_⟩ := originalRows checked.granted
  obtain ⟨_,_,no,_⟩ := originalRows checked.refused
  exact Bool.and_eq_true_iff.mpr ⟨(exactPromises yes).mpr one,(exactPromises no).mpr two⟩

#print axioms validity
#print axioms sound
#print axioms equivalent
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
