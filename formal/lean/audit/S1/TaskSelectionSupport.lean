import TaskSelectionActions

/-! Cover all reachable task tables, including the intermediate table
    after a successful spawn and the table left after reaping a worker. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

variable {a : Input} {q : Pc} {f : Func} {c : Control} {s : State}
    {testC : VC.Test Raw.Window} {d : X Change}

variable {x : Frame Pc} {r : Tasks.Pool (Frame Pc) (Payload obs)} {t : Nat}

variable {z y : Tasks.State (Frame Pc) (Payload obs) Raw.Full.Fault}

def Checked (p : Schema.Program) (obs : Obs) :
    Tasks.State (Frame Pc) (Payload obs) Raw.Full.Fault → Prop
  | .running pool => pool.tasks.Valid fun _ item => match item with
    | .live _ w => Covered p obs w
    | .done .. => True
  | _ => True

variable [DecidableEq (Payload obs)]

theorem retained (ok : program p a obs false (accepted test) = true)
    (before : Checked p obs z) (move : Tasks.Step (machine p (driver a fallback obs)) z y) :
    Checked p obs y := by
  cases move with
  | @schedule pool j tag frame _ active act =>
    rw [Checked] at before
    have cont := issued (fallback := fallback) (x := frame) ok (before.2 _ _ active).2
    change Continues p obs ((machine p (driver a fallback obs)).dispatch frame) at cont
    generalize (machine p (driver a fallback obs)).dispatch frame = action at cont act
    cases act <;> simp only [Checked,Tasks.Pool.resume,Tasks.Pool.replaceCell] <;>
      simp only [Continues] at cont
    all_goals first
      | contradiction
      | trivial
      | exact before.replace active trivial
      | exact before.replace active cont
      | exact before.replace active (cont _)
      | exact before.replace active (cont.2 _)
      | exact (before.replace active (cont.2 _)).push cont.1
      | exact (before.replace active (cont _)).erase _

theorem reachable (ok : program p a obs false (accepted test) = true)
    (path : Tasks.Reachable (machine p (driver a fallback obs)) (boot obs) y) :
    Checked p obs y := by
  induction path with
  | refl => exact (Tasks.Table.valid_empty _).push trivial
  | step _ go ih => exact retained ok ih go

theorem decided (ok : program p a obs false (accepted test) = true) (n : Nat) :
    ∃ v, directRun p obs a fallback test n = some v := by
  refine Tasks.Selection.Terminal.Search.total (Explore.precise (p := p) (D := driver a fallback obs))
    (Tasks.Selection.Terminal.Search.start 0 (.task .start)) ?_ (policy fallback test) n
  intro pool path j tag frame active
  have all := reachable ok path
  rw [Checked] at all
  exact offered (x := frame) (all.2 _ _ active).2

#print axioms retained
#print axioms reachable
#print axioms decided
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
