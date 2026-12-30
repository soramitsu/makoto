import HostFlowDynamicCallRows
import EchoRecordTable
import HostFlowDynamicForward

/-! Extend ordinary call-closed subsets to the pair refinement rules.
    Compare the generated obligations of the projected program with
    the original ones, retaining the priority of the host generator.
    Constructors use the published answers. Counter updates and their
    callers also need checked code shapes. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Pairs
open Schema Raw Full Raw.Full.Goal Raw.Full.Goal.Package
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

abbrev Questions := List PairQuestions.Row

private def equalRow (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

def issued (qs : Questions) := qs.map (·.goal)

def pair (p q : Schema.Program) (f : Func) : Bool :=
  letI : DecidableEq Obligation := equalRow
  (HostQuestions.goals p f).isNone &&
  (PairQuestions.goals p f).any fun rows =>
  (PairQuestions.goals q f).any fun qs =>
    decide (issued rows = issued qs) &&
    ((StatsConstructor.plan q f).isSome || EchoLock.Record.accept q f ||
      (Counter.generate q f).isSome || Counter.Forward.inspect q f)

def check (p : Schema.Program) (keep : Nat → Bool) : Bool :=
  let q := Subset.program p keep
  wide p == wide q && Calls.accepts handed q && layered q &&
    q.fns.all fun f => f.body.isNone || equalRows p q f || pair p q f

variable [Meaning] {p : Schema.Program} {f : Func} {i : Nat} {t : Packet}
    {keep : Nat → Bool} {qs : Questions} {c : StatsConstructor.Plan}

theorem constructor (plan : StatsConstructor.plan p f = some c)
    (made : PairQuestions.goals p f = some qs) (valid : Wrapper.AllGoals p (issued qs)) :
    StatsConstructor.AllValid p c.questions := by
  have generated : StatsConstructor.goals p f = some c.questions := by
    simp [StatsConstructor.goals,plan]
  simp only [PairQuestions.goals,PairQuestions.constructor,generated,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at made
  obtain ⟨_,same,_,_,rfl⟩ := made
  cases same
  intro q mem
  apply valid
  apply List.mem_map.mpr
  exact ⟨⟨decide (q.kind = .refinement),q.goal⟩,
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨q,mem,rfl⟩),rfl⟩

/-- Recover the ordered questions at the very same index, then move
    their validity to the smaller function table with identical types. -/
theorem transferred (ordered : Ordered p t) (idx : p.fns[i]? = some f)
    (has : f.body.isSome = true) (ok : pair p (Subset.program p keep) f = true) :
    ∃ qs, PairQuestions.goals (Subset.program p keep) f = some qs ∧
      (i,issued qs) ∈ t.functions ∧ Wrapper.AllGoals (Subset.program p keep) (issued qs) := by
  simp only [pair,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨absent,rows,original,qs,part,same,_⟩ := ok
  obtain ⟨_,mem,picked,proof⟩ := ordered.atBody idx has
  simp only [EchoProgram.picked,absent,original,Option.map_some] at picked
  cases picked
  refine ⟨qs,part,?_,?_⟩
  · rw [← same]
    exact mem
  rw [← same]
  exact fun goal inside => (Obligation.withTypes (p := p) (q := Subset.program p keep)
    rfl goal).mp (proof goal inside)

theorem covered (ordered : Ordered p t) (ok : check p keep = true) :
    Composed.Covered (Subset.program p keep) := by
  intro j g fn active
  obtain ⟨idx,_⟩ := Subset.original fn active
  have chosen := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 g (List.mem_of_getElem? fn)
  rcases Bool.or_eq_true_iff.mp chosen with left | right
  · rcases Bool.or_eq_true_iff.mp left with empty | same
    · simp [Option.isNone_iff_eq_none.mp empty] at active
    obtain ⟨gs,original,part⟩ := equalRows.sound same
    apply Composed.ordinary part
    intro goal mem
    exact (Obligation.withTypes (p := p) (q := Subset.program p keep) rfl goal).mp
      (Split.original ordered (fun _ => true) j rfl g gs idx active original goal mem)
  obtain ⟨qs,part,_,valid⟩ := transferred ordered idx active right
  simp only [pair,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists,
    Bool.or_eq_true] at right
  obtain ⟨_,_,_,_,_,_,role⟩ := right
  intro Q
  rcases role with ((⟨c,plan⟩ | record) | ⟨rows,test⟩) | forward
  · exact Composed.constructorRule plan (constructor plan part valid)
  · exact EchoLock.Record.rule record
  · exact Counter.rule test
  exact Counter.Forward.rule forward

theorem allocation (ordered : Ordered p t) (ok : check p keep = true)
    (hosts : Machine.VC.NoHostBodies p = true) (decl : HostReserve.Bridge.declarations p = true)
    (inside : keep i = true) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i := by
  have proof := covered ordered ok
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨layout,accepted⟩,levels⟩,_⟩ := ok
  exact HostReserve.VC.Package.slotIff.mp (HostReserve.VC.Package.projectedSlot layout
    (Composed.package accepted levels proof) hosts decl inside)

#print axioms constructor
#print axioms transferred
#print axioms covered
#print axioms allocation
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Pairs
