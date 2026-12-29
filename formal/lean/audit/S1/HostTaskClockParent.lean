import HostTaskClockCut

/-! A checked residual for Echo's parent. Constructors and wrappers
    still take precedence. Recognize an expired publication only by
    checking the same site again with one more tick. For an option
    branch check every Core step using the requested budget, including
    the hidden return path. A short batch publishes no successor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

inductive Decision where
  | proceed (act : Mutex.Act)
  | exhausted
  | overrun (stop : Nat)

def Decision.action : Decision → Mutex.Act
  | .proceed act => act
  | .exhausted | .overrun _ => .fault .limit

def extraTick (b : Raw.Budget) : Raw.Budget := {b with steps := b.steps+1}

def publication (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) : Bool :=
  spent Raw.machine b q.ctrl && q.ctrl.ticks == b.steps &&
    ((wrapper p (extraTick b) q).isSome || (make p (extraTick b) q).isSome)

def bound (b : Raw.Budget) (q : Mutex.Start) (stop : Nat) (act : Mutex.Act) : Decision :=
  if spent Raw.machine b q.ctrl then .exhausted
  else if b.steps < stop then .overrun stop else .proceed act

def finish (z : Mutex.Start × Option Raw.Full.Value) : Mutex.Act :=
  match z.2 with
  | none => .next z.1
  | some v => .ret v

/-- The diagnostic replay changes just the clock and is never run
    as a replacement for the requested transition. -/
def diagnose (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) (k : Tasks.Kind) : Decision :=
  let longer := {b with steps := max b.steps (q.ctrl.ticks+4)}
  match unwrap p longer q k with
  | some z => if b.steps < z.1.ctrl.ticks then
      bound b q z.1.ctrl.ticks (.fault .invalid)
    else .proceed (.fault .invalid)
  | none => .proceed (.fault .invalid)

def option (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) (k : Tasks.Kind) : Decision :=
  match unwrap p b q k with
  | some z => bound b q z.1.ctrl.ticks (finish z)
  | none => diagnose p b q k

def ordinary (b : Raw.Budget) (q : Mutex.Start) : Mutex.Act → Decision
  | .fault why => .proceed (.fault why)
  | .next u => bound b q u.ctrl.ticks (.next u)
  -- Every offered parent continuation has the same clock on denial
  -- and every possible task id. HostTaskClockSpawn proves this below.
  | .spawn tag child k => bound b q (k none).ctrl.ticks (.spawn tag child k)
  | act => if spent Raw.machine b q.ctrl then .exhausted else .proceed act

def classify (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) (act : Mutex.Act) : Decision :=
  if q.ctrl.live.fid != 10 then .proceed act
  else if publication p b q then .exhausted
  else if (q.aux 14).isSome then option p b q .atomic
  else if (q.aux 9).isSome then option p b q .mutex
  else ordinary b q act

def checkedTail (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    Mutex.Machine :=
  let old := Rounds.workerTail p a worker
  {old with dispatch := fun q => (classify p a.budget q (old.dispatch q)).action}

abbrev checkedMachine (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :=
  machine p a.budget a.oracle (checkedTail p a worker)

variable {b : Raw.Budget} {a : HostBox.Request emptyObs} {worker : Raw.Budget}
    {u : Mutex.Start} {k : Tasks.Kind} {act : Mutex.Act} {n : Nat}

theorem backed (ok : publication p b q = true) :
    spent Raw.machine b q.ctrl = true ∧ q.ctrl.ticks = b.steps ∧
      ((∃ x, wrapper p (extraTick b) q = some x) ∨ (∃ x, make p (extraTick b) q = some x)) := by
  simp only [publication,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Option.isSome_iff_exists] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem unchanged (other : q.ctrl.live.fid ≠ 10) :
    (checkedTail p a worker).dispatch q = (Rounds.workerTail p a worker).dispatch q := by
  simp [checkedTail,classify,other,Decision.action]

theorem unsupported (no : publication p b q = false)
    (first : q.aux 9 = none) (second : q.aux 14 = none) :
    classify p b q (.fault .invalid) = .proceed (.fault .invalid) := by
  simp [classify,no,first,second,ordinary]

theorem invalidOption (miss : unwrap p b q k = none)
    (bad : unwrap p {b with steps := max b.steps (q.ctrl.ticks+4)} q k = none) :
    option p b q k = .proceed (.fault .invalid) := by
  simp [option,diagnose,miss,bad]

theorem diagnosed (miss : unwrap p b q k = none)
    (limit : (option p b q k).action = .fault .limit) :
    ∃ z, unwrap p {b with steps := max b.steps (q.ctrl.ticks+4)} q k = some z ∧
      b.steps < z.1.ctrl.ticks := by
  simp only [option,miss,diagnose] at limit
  split at limit
  case h_2 => simp [Decision.action] at limit
  rename_i z found
  split at limit
  · exact ⟨z,found,by assumption⟩
  simp [Decision.action] at limit

theorem fits (ok : bound b q n act = .proceed act) :
    spent Raw.machine b q.ctrl = false ∧ n ≤ b.steps := by
  unfold bound at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨Bool.eq_false_iff.mpr (by assumption),by omega⟩

theorem overlong (ok : bound b q n act = .overrun n) :
    spent Raw.machine b q.ctrl = false ∧ b.steps < n := by
  unfold bound at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨Bool.eq_false_iff.mpr (by assumption),by assumption⟩

theorem Cut.expired (h : Cut bs p q d) :
    publication p input.budget (after p q d) = true := by
  have time : (after p q d).ctrl.ticks = input.budget.steps := h.spent.1
  have extra : (wrapper p (extraTick input.budget) (after p q d)).isSome = true := h.extra
  simp [publication,h.spent.2,time,extra]

theorem Cut.limit (h : Cut bs p q d)
    (worker : Raw.Budget) :
    (checkedTail p packet worker).dispatch (after p q d) = .fault .limit := by
  change (classify p input.budget _ _).action = _
  simp [classify,h.atSite.2.1,h.expired,Decision.action]

theorem Cut.stillFails (h : Cut bs p q d)
    (worker : Raw.Budget) :
    FailedRun bs p packet (checkedTail p packet worker) .limit :=
  h.failed (h.limit worker)

#print axioms backed
#print axioms unchanged
#print axioms unsupported
#print axioms invalidOption
#print axioms diagnosed
#print axioms fits
#print axioms overlong
#print axioms Cut.expired
#print axioms Cut.limit
#print axioms Cut.stillFails
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
