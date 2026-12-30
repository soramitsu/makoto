import HostMixedPrefixCases
import HostMixedReceiptListener

/-! Choose the recording allowance from each caller's actual fuel.
    Missing recordings only retain a residual execution test when the
    independent prefix scan also fails. Successful recordings still
    require the scheduler at every affordable handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open Entry.Transcript (capture)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Front
variable {p : Schema.Program} {obs : Machine.Obs} {cap : Nat} {a : HostReserve.VC.Input}
    {tape : Machine.Tape obs} {base : Drivers} {bs : List UInt8}

theorem unknown {mode : Scope} :
    ¬ mode.covers cap cap ↔ mode = .unknown := by
  cases mode <;> simp [Scope.covers]

def obligations (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (tape : Machine.Tape obs) (n : Nat) : Prop :=
  match capture p (reference a tape n) with
  | some r =>
    ∀ f c t, Boot p (reference a tape n) f c t →
      ∀ i, 1 < i → ∀ o, jobsAt p a base tape r o n i f t
  | none =>
    inspect p (reference a tape n) = .unknown → ∀ o,
      let z := budgets a n n
      residual p base z o tape (Dispatch.start p (actual z o tape))

def Adaptive (bs : List UInt8) (p : Schema.Program) (base : Drivers) :=
  ∀ a, Awake a → a.next = 0 → a.fuel = 2 → a.budget.steps = 2 →
    ∀ obs tape, ¬ Recorded bs p obs a tape →
      ∀ n, 1 < n → obligations p base a tape n

theorem adaptive (dec : Raw.decodeAll bs = some p) :
    OutsideAtZero bs p base ↔ Adaptive bs p base := by
  constructor
  · intro safe a active zero fuel step obs tape missed n high
    have h := (exactCases dec n).mp safe a active zero fuel step obs tape missed
    unfold tests at h
    unfold obligations
    cases ran : capture p (reference a tape n) with
    | some r => rw [ran] at h; exact fun f c t boot i room o => h f c t boot n i high room o
    | none => rw [ran] at h; exact fun miss => h n high (unknown.mpr miss)
  intro h a active zero obs tape missed o
  have ok := h (budgets a 2 2) (awakeBudgets active (by decide) (by decide))
    zero rfl rfl obs tape (missingBudgets missed 2 2) a.fuel active.2.2.2.2
  simp only [Dispatch.read,EchoLock.decodeExact,dec]
  unfold obligations at ok
  split at ok
  · rename_i r ran
    apply (exactJobs (base := base) ran o a.fuel a.budget.steps).mpr
    exact fun f c t boot => ok f c t boot _ active.2.2.2.1 o
  · by_cases openCase : inspect p (reference (budgets a 2 2) tape a.fuel) = .unknown
    · exact covers active (ok openCase o)
    have paid : (inspect p (reference (budgets a 2 2) tape a.fuel)).covers a.fuel a.fuel :=
      Classical.byContradiction fun miss => openCase (unknown.mp miss)
    obtain ⟨site,ticks,stopped⟩ := entry paid o a.next a.budget.steps
    change Dispatch.start p (actual a o tape) = .ordinary (.rejected .limit site ticks) at stopped
    rw [stopped]
    rfl

open Answers.Prefix ServiceRows ServiceRows.Discharged.Binding
open QuestionText

theorem listener {observer bytes : List UInt8} {d : Document} {packet : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (d,p,packet,ls))
    (ready : check p = true) {minimum extra : Nat} (room : 57 ≤ minimum)
    (paid : 13 ≤ extra+1) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
        Adaptive bs p base := by
  obtain ⟨table,_,seen,_⟩ := Receipts.Listener.checked ok
  exact (retryCertificate seen ready room paid pick worker prior).trans
    (and_congr Iff.rfl (adaptive table.decoded))

#print axioms unknown
#print axioms adaptive
#print axioms listener
end Front
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
