import HostFlowDynamicPaid

/-! On discovered task entries require exactly the semantic row.
    This preserves both resource quantifiers and the totality
    judgment. All other bodies use the independent source proof. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {plan : Plan} {ids : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)} {next : Nat}

variable {i : Nat}

namespace Generated
open HostReserve.VC.Bound (threshold)

def Selected (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (drivers : Drivers) :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ next, ∀ i ∈ ids,
    ∀ (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
      ∀ args, Static.Admissible p f args → @Requires m p f args → ∀ input,
        (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w fuel,
          let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
          @Coverage.Valid obs m bs p a f (drivers obs a) true) ∧
        (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
          0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w fuel, threshold b ≤ fuel →
          let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
          @Coverage.Valid obs m bs p a f (drivers obs a) false)

/-- The remaining semantic duties depend on the model and the ordered
    obligations. The algorithm used to construct the model is immaterial. -/
theorem semanticRows (dec : decodeAll bs = some p) (left : remaining p = some ids)
    (model : ∃ m, Raw.Full.Goal.Follows p m) (ordered : Discharged.Valid p t) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers := by
  constructor
  · intro rest
    have run := routes (drivers := drivers) dec model ordered left
    unfold remaining at left
    split at left
    · cases Option.some.inj left
      exact Coverage.Transcript.correct dec (run.mp (empty p drivers))
    simp only [Plan.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at left
    obtain ⟨_,groups,rfl⟩ := left
    refine ⟨Raw.uniqueAt dec,model,?_⟩
    intro m eqs
    letI : Meaning := m
    refine ⟨(ordered m eqs).declarations,?_⟩
    intro next i f code slot body args legal pre input
    cases hit : CallsToLeaf.pending p (discover p).groups i with
    | true =>
      exact rest m eqs next i (List.mem_filter.mpr ⟨bodyIndex slot body,hit⟩)
        f code slot body args legal pre input
    | false =>
      obtain ⟨safety,total⟩ := paid (drivers := drivers) (next := next)
        eqs dec ordered groups hit f code slot body args legal pre input
      refine ⟨fun b pos obs w k => Coverage.sound dec (safety b pos obs w k),?_⟩
      intro must
      obtain ⟨d,s,finish⟩ := total must
      exact ⟨d,s,fun b pos deep long obs w k room =>
        Coverage.sound dec (finish b pos deep long obs w k room)⟩
  intro cert m eqs next i _
  exact (cert.2.2 m eqs).2 next i

theorem selected (ok : check bs = some (p,t,ids)) (goals : AllGoals p t) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨dec,gen,checks,left⟩ := accepted.mp ok
  obtain ⟨model,equiv⟩ := table gen checks
  exact semanticRows dec left model (equiv.mp goals)

theorem replaySelected (yes : replay bs profile base rows = some (p,t,ids)) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers :=
  selected (rechecked yes).1 (independent yes).2.2.2.1

#print axioms semanticRows
#print axioms selected
#print axioms replaySelected
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
