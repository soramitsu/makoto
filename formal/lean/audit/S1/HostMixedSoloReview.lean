import HostMixedSoloRun

/-! The same single recording and scheduler scan apply to every
    entry. A missed recording retains all original host and heap choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

open Ceiling (reference budgets atBoundary jobsAt)
open Entry.Transcript (capture Report)
variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {base : Drivers}
    {cap steps : Nat} {report : Report obs}

def afterEntry (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (tape : Machine.Tape obs) (o : Heap.Oracle) (n i depth : Nat) (r : Report obs)
    (f : Schema.Func) (t : Store) :=
  let x := budgets a n i
  let req := actual x o tape
  let m := machine p req.budget req.oracle (base obs x)
  let q := atBoundary r tape a.next (HostBox.start req f t).stock
  Duties m (start m q depth)

theorem afterIff (h : Awake a) (steps n i : Nat) :
    jobsAt p a base tape report o n i f t ↔
      (report.length ≤ n → Entry.Transcript.required report ≤ i → report.result = none →
        afterEntry p base a tape o n i steps report f t) := by
  have id : (actual (budgets a n i) o tape).fid = 10 := h.1
  constructor
  · intro jobs fuel room handoff
    exact (entry id _ steps).mp (jobs fuel room handoff)
  intro duties fuel room handoff
  exact (entry id _ steps).mpr (duties fuel room handoff)

def Session (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (tape : Machine.Tape obs) (cap steps : Nat) : Prop :=
  match capture p (reference a tape cap) with
  | some r =>
    ∀ f c t, Boot p (reference a tape cap) f c t →
      ∀ n i, 1 < n → 1 < i → ∀ o,
        r.length ≤ n → Entry.Transcript.required r ≤ i → r.result = none →
          afterEntry p base a tape o n i steps r f t
  | none =>
    ∀ n, 1 < n → ∀ o,
      let z := budgets a n n
      Ceiling.residual p base z o tape (Dispatch.start p (actual z o tape))

theorem session (h : Awake a) :
    Ceiling.review p base a tape cap ↔ Session p base a tape cap steps := by
  unfold Ceiling.review Session
  cases capture p (reference a tape cap) with
  | none => exact Iff.rfl
  | some r =>
    constructor
    · intro jobs f c t boot n i fuel room o
      exact (afterIff h steps n i).mp (jobs f c t boot n i fuel room o)
    intro duties f c t boot n i fuel room o
    exact (afterIff h steps n i).mpr (duties f c t boot n i fuel room o)


#print axioms afterIff
#print axioms session
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
