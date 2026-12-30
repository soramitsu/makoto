import DataStreamDecision

/-! Discharge entire regular packages using regenerated questions.
    The rule is independent of the number of reads, branches and
    functions. Every path must pass with its own hypotheses. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def proves : Ukehi.Claim → Bool
  | .obligation g =>
    decide (g.claim ∈ g.hyps) || Source.sufficient (reduce g.hyps g.claim)
  | .example t => Source.sufficient t

def inspect (bs : List UInt8) : Option (Schema.Program × Packet) := do
  let p ← Subset.readCore bs
  guard (Receipts.Regular.permits p)
  let t ← generate p
  guard (Receipts.Table.localChecks p t)
  return (p,t)

def verify (bs : List UInt8) : Option (Schema.Program × Packet) := do
  let (p,t) ← inspect bs
  guard ((published t).all proves)
  return (p,t)

variable {p : Schema.Program} {bs : List UInt8} {t : Packet}

theorem proof [Meaning] {x : Ukehi.Claim} (ok : proves x = true) : x.valid p := by
  cases x with
  | obligation g =>
    intro ρ _ facts
    rcases Bool.or_eq_true_iff.mp ok with mem|hit
    · exact facts _ (of_decide_eq_true mem)
    have h := Source.truth p ρ hit
    unfold Term.holds at *
    rw [preserves facts] at h
    exact h
  | «example» a => exact fun ρ => Source.truth p ρ ok

theorem read (ok : inspect bs = some (p,t)) :
    Subset.readCore bs = some p ∧ Receipts.Regular.permits p = true ∧
    generate p = some t ∧ Receipts.Table.localChecks p t = true ∧
    Generated.check bs = some (p,t,[]) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,guarded] at ok
  obtain ⟨p,dec,_,pass,_,gen,_,checks,rfl,rfl⟩ := ok
  exact ⟨dec,pass,gen,checks,Generated.accepted.mpr
    ⟨by rw [← Subset.readExact]; exact dec,gen,checks,by rw [Generated.remaining,if_pos pass]⟩⟩

theorem packets (ok : inspect bs = some (p,t)) (goals : Generated.AllGoals p t) :
    Source.Packages p ∧ ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,pass,gen,checks,run⟩ := read ok
  refine ⟨?_,Generated.correct run goals⟩
  intro m eqs
  letI : Meaning := m
  exact Receipts.Regular.ofGoals pass gen checks eqs (goals m eqs)

theorem verified (ok : verify bs = some (p,t)) :
    inspect bs = some (p,t) ∧ Generated.AllGoals p t := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,guarded,List.all_eq_true] at ok
  obtain ⟨_,_,run,_,all,rfl,rfl⟩ := ok
  refine ⟨run,?_⟩
  intro m _ g mem
  letI : Meaning := m
  exact proof (all g mem)

theorem certified (ok : verify bs = some (p,t)) :
    (∀ r, Represents bs r ↔ r = p) ∧ generate p = some t ∧
    (∃ m, Follows p m) ∧ Generated.AllGoals p t ∧ Source.Packages p ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨run,goals⟩ := verified ok
  obtain ⟨dec,_,gen,checks,_⟩ := read run
  rw [Subset.readExact] at dec
  exact ⟨uniqueAt dec,gen,(Generated.table gen checks).1,goals,packets run goals⟩

#print axioms proof
#print axioms read
#print axioms packets
#print axioms verified
#print axioms certified
end Makoto.S1.Raw.Full.Calls.Series.Control
