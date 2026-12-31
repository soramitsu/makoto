import HostFlowDynamicGenerated
import DataStreamReserve

/-! Recover the reader plan and every specification, lemma, body and
    example row from the same Core bytes. Add just the regular package
    checks not already enforced by the reader. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Source
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

/-- No signatures, body shapes, indices or obligation rows supplied. -/
def inspect (bs : List UInt8) : Option (Schema.Program × Plan × Packet) := do
  let (p,q) ← Series.verify bs
  guard (layered p &&
    p.fns.all (fun f => !f.body.isSome || (Goal.goals p f).isSome) &&
    p.examples.all (fun e => (ExampleGoals.plan p e).isSome))
  let t ← generate p
  guard (Receipts.Table.localChecks p t)
  return (p,q,t)

variable {bs : List UInt8} {p : Schema.Program} {q : Plan} {t : Packet}

structure Prepared (bs : List UInt8) (p : Schema.Program) (q : Plan) (t : Packet) : Prop where
  reader : Series.verify bs = some (p,q)
  regular : Receipts.Regular.permits p = true
  packet : generate p = some t
  checks : Receipts.Table.localChecks p t = true
  generated : Generated.check bs = some (p,t,[])

theorem prepare (ok : inspect bs = some (p,q,t)) : Prepared bs p q t := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists,guarded,Bool.and_eq_true] at ok
  obtain ⟨p,_,reader,_,⟨⟨levels,bodies⟩,examples⟩,_,packet,_,checks,rfl,rfl,rfl⟩ := ok
  have facts := Series.checked reader
  have pass : Receipts.Regular.permits p = true := by
    simp only [Receipts.Regular.permits,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨facts.calls,levels⟩,facts.host⟩,bodies⟩,facts.alloc⟩,examples⟩
  have dec : decodeAll bs = some p := by rw [← Subset.readExact]; exact facts.read
  exact ⟨reader,pass,packet,checks,Generated.accepted.mpr
    ⟨dec,packet,checks,by rw [Generated.remaining,if_pos pass]⟩⟩

/-- The regular and allocating packages hold for all models of the
    decoded equations, for every allocation cursor. -/
def Packages (p : Schema.Program) : Prop :=
  ∀ m, Follows p m → @Goal.Package.Correct m p ∧
    @HostReserve.VC.Package.Declarations m p ∧
    ∀ next, @HostReserve.VC.Package.AllGoals m p next ∧
      @HostReserve.VC.Package.Correct m p next

theorem packages (ok : inspect bs = some (p,q,t)) (goals : Generated.AllGoals p t) :
    Packages p := by
  have h := prepare ok
  intro m eqs
  letI : Meaning := m
  exact Receipts.Regular.ofGoals h.regular h.packet h.checks eqs (goals m eqs)

/-- A table generated from the decoded reader suffices. The model
    and empty remainder are derived, never presumed. -/
theorem generated (ok : inspect bs = some (p,q,t)) :
    (∀ r, Represents bs r ↔ r = p) ∧ generate p = some t ∧
    (∃ m, Follows p m) ∧ (Generated.AllGoals p t ↔ Discharged.Valid p t) ∧
    (Generated.AllGoals p t → Packages p ∧
      ∀ drivers, Coverage.Transcript.Certified bs p drivers) := by
  have run := (prepare ok).generated
  obtain ⟨unique,gen,model,valid,_⟩ := Generated.source run
  exact ⟨unique,gen,model,valid,fun goals => ⟨packages ok goals,Generated.correct run goals⟩⟩

#print axioms prepare
#print axioms packages
#print axioms generated
end Makoto.S1.Raw.Full.Calls.Series.Source
