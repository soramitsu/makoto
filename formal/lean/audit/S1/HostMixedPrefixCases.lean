import HostMixedPrefixCut

/-! The input to the scan is the decoded parent request. A terminal
    prefix discharges its entry for every fuel, cursor, step allowance
    and allocation oracle. An unfinished prefix discharges the
    requested range of short tests. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open Entry.Transcript (capture adjust)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Front
variable {p : Schema.Program} {obs : Machine.Obs} {req : HostBox.Request obs}
    {cap n : Nat} {a : HostReserve.VC.Input} {tape : Machine.Tape obs}
    {base : Drivers} {bs : List UInt8}

def inspect (p : Schema.Program) (req : HostBox.Request obs) : Scope :=
  if req.budget.depth = 0 then .terminal else
  match p.fns[req.fid]?,Raw.beginAt Raw.machine p req.fid with
  | some f,some c =>
    match Calls.prepare p f req.args with
    | some t => scan p f req.budget req.oracle req.fuel c (HostBox.start req f t)
    | _ => .unknown
  | _,_ => .unknown

theorem entry (ok : (inspect p req).covers req.fuel n)
    (o : Heap.Oracle) (next steps : Nat) :
    let z := recap (adjust req req.tape o next n) steps
    ∃ site ticks, Dispatch.start p z = .ordinary (.rejected .limit site ticks) := by
  let z := recap (adjust req req.tape o next n) steps
  suffices h : ∃ site ticks, HostReserve.enter p z = .rejected .limit site ticks by
    obtain ⟨site,ticks,bad⟩ := h
    exact ⟨site,ticks,Dispatch.givenUp bad (by simp)⟩
  unfold inspect at ok
  simp only [z,HostReserve.enter,recap,adjust]
  split at ok
  · rename_i zero
    rw [if_pos zero]
    exact ⟨0,0,rfl⟩
  · rename_i deep
    rw [if_neg deep]
    split at ok
    · rename_i f c slot start
      simp only [slot,start]
      split at ok
      · rename_i t frame
        simp only [frame]
        exact limited (u := z.budget) ok rfl o next (HostBox.start z f t).stock
      · exact False.elim ok
    · exact False.elim ok

def tests (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (tape : Machine.Tape obs) (cap : Nat) : Prop :=
  match capture p (reference a tape cap) with
  | some r =>
    ∀ f c t, Boot p (reference a tape cap) f c t →
      ∀ n i, 1 < n → 1 < i → ∀ o, jobsAt p a base tape r o n i f t
  | none =>
    ∀ n, 1 < n → ¬ (inspect p (reference a tape cap)).covers cap n → ∀ o,
      let z := budgets a n n
      residual p base z o tape (Dispatch.start p (actual z o tape))

theorem exactTests : review p base a tape cap ↔ tests p base a tape cap := by
  unfold review tests
  cases capture p (reference a tape cap)
  case some => exact Iff.rfl
  constructor
  · exact fun h n high _ => h n high
  intro h n high o
  by_cases covered : (inspect p (reference a tape cap)).covers cap n
  · obtain ⟨site,ticks,stopped⟩ := entry covered o a.next n
    change Dispatch.start p (actual (budgets a n n) o tape) =
      .ordinary (.rejected .limit site ticks) at stopped
    dsimp only
    rw [stopped]
    rfl
  exact h n high covered o

def Cases (bs : List UInt8) (p : Schema.Program) (base : Drivers) (cap : Nat) :=
  ∀ a, Awake a → a.next = 0 → a.fuel = 2 → a.budget.steps = 2 →
    ∀ obs tape, ¬ Recorded bs p obs a tape → tests p base a tape cap

theorem exactCases (dec : Raw.decodeAll bs = some p) (cap : Nat) :
    OutsideAtZero bs p base ↔ Cases bs p base cap := by
  rw [reviews dec cap]
  exact ⟨fun h a act zero fuel step obs tape miss =>
    exactTests.mp (h a act zero fuel step obs tape miss),
    fun h a act zero fuel step obs tape miss =>
    exactTests.mpr (h a act zero fuel step obs tape miss)⟩

open Answers.Prefix

theorem certified (ok : echo bs = some p) (ready : check p = true)
    {minimum extra : Nat} (room : 57 ≤ minimum) (paid : 13 ≤ extra+1)
    (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) (cap : Nat) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (LaterCases pick bs p minimum extra worker ∧ Fallback pick bs p base) ∧
      Cases bs p base cap :=
  (retryCertificate ok ready room paid pick worker prior).trans
    (and_congr Iff.rfl (exactCases (Transcript.checked ok).1 cap))

#print axioms entry
#print axioms exactTests
#print axioms exactCases
#print axioms certified
end Front
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
