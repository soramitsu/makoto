import HostMixedReaderControl

/-! Concatenate the two ordinary main statements with the nested run.
    The last assignment advances in one further tick. All three
    transitions use main's actual cursor and allocation supply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

variable {x : Second obs}

def parent (req : HostBox.Request obs) (r : Sample obs) (s : Machine.Memory obs) :=
  pack s req.next (HostBox.start req r.parent r.frame).stock

def after (req : HostBox.Request obs) (r : Sample obs) (x : Second obs) :=
  parent req r (Machine.Nest.resume x.answer (receive r x))

def final (req : HostBox.Request obs) (r : Sample obs) (x : Second obs) :=
  parent req r (configured r x)

theorem path (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Live Raw.machine (engine obs req.oracle) p r.parent (clock r x)
      (x.answer.choices.length + 2) (startAt r x) (resumed req r.parent r.frame r.answer)
      (returned r x) (after req r x) := by
  have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (layout h ok).1).1).1
  obtain ⟨copy,copyShape⟩ := firstCopy h ok ran
  obtain ⟨call,valid,callShape⟩ := openCall h ok ran
  let stock := (HostBox.start req r.parent r.frame).stock
  have left := hostStep (stack := (startAt r x).live.stack) (f := r.parent)
    (s := Machine.Nest.resume r.answer (Reader.receive r.frame r.answer))
    (d := {data := copied r}) allowed copy req.oracle req.next stock
  have right := hostStep (stack := (ctrl r x 2 (ticks r+1)).live.stack) (f := r.parent)
    (s := copied r) (d := {data := Machine.Nest.lift (waiting r) (start r x)})
    allowed call req.oracle req.next stock
  have nested := embed allowed valid ran.run (delivered h ok ran)
    r.parent (saved r x) req.oracle req.next stock
  refine Live.more ⟨left,copyShape,?_,rfl⟩ ?_
  · change (Raw.step Raw.machine p _ {} _).status = _
    rw [firstStep]
  change Live _ _ _ _ _ _ (Raw.step Raw.machine p _ {} _).state _ _ _
  rw [firstStep]
  refine Live.more ⟨right,callShape,?_,rfl⟩ ?_
  · change (Raw.step Raw.machine p _ {} (ctrl r x 2 (ticks r+1))).status = _
    rw [secondStep h ran]
  change Live _ _ _ _ _ _ (Raw.step Raw.machine p _ {} (ctrl r x 2 (ticks r+1))).state _ _ _
  rw [secondStep h ran]
  exact nested

theorem last (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Live Raw.machine (engine obs req.oracle) p r.parent (lastClock r x) 1
      (returned r x) (after req r x) (listener r x) (final req r x) := by
  have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (layout h ok).1).1).1
  obtain ⟨copy,copyShape⟩ := lastCopy h ok ran
  have actual := hostStep (stack := (returned r x).live.stack) (f := r.parent)
    (s := Machine.Nest.resume x.answer (receive r x))
    (d := {data := configured r x}) allowed copy req.oracle req.next
    (HostBox.start req r.parent r.frame).stock
  refine Live.more ⟨actual,copyShape,?_,rfl⟩ ?_
  · change (Raw.step Raw.machine p _ {} _).status = _
    rw [lastStep]
  change Live _ _ _ _ _ _ (Raw.step Raw.machine p _ {} _).state _ _ _
  rw [lastStep]
  exact .here _ _

#print axioms path
#print axioms last
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
