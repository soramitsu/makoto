import HostCellEntryRouteTime

/-! A single traversal either finishes ordinary evaluation, preserving
    the actual error or the entire return history, or hands the reached
    state to the scheduler. The host and allocation effects occur once. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

inductive Result (obs : Machine.Obs) where
  | ordinary (out : Transcript.Run obs)
  | handoff (q : Node obs)

def choose : Option (Node obs) → Transcript.Run obs → Result obs
  | some z,_ => .handoff z
  | none,r => .ordinary r

def prior (d : HostBox.Change obs) : Result obs → Result obs
  | .ordinary out => .ordinary (out.before d)
  | .handoff z => .handoff z

def eval (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Result obs
  | 0,c,_ => .ordinary (.rejected .limit (Raw.Full.place Raw.machine c.live.stack) c.ticks)
  | n+1,c,s =>
    let bad := fun e => Outcome.rejected e (Raw.Full.place Raw.machine c.live.stack) (c.ticks+1)
    if spent Raw.machine b c then .ordinary (bad .limit) else
    match effectAt Raw.machine (engine obs o) p f s c.live.stack with
    | .error .invalid => choose (boundary p b c s) (bad .invalid)
    | .error e => .ordinary (bad e)
    | .ok d =>
      let e := Raw.step Raw.machine p b d.advice c
      if (engine obs o).shape p f d.data then
        match e.status,d.result with
        | .running,none => prior d (eval p f b o n e.state d.data)
        | .returned,some value =>
          if (engine obs o).finish p f d.data value then
            .ordinary (.success ⟨e.state,d.data,value,[d.advice],[d.data]⟩)
          else .ordinary (bad .invalid)
        | _,_ => .ordinary (bad .trapped)
      else .ordinary (bad .invalid)

theorem keep :
    prior d (choose hit out) = choose hit (out.before d) := by
  cases hit <;> rfl

theorem splitRun :
    eval p f b o n c s =
      choose (seek p f b o n c s) (drive Raw.machine (engine obs o) p f b n c s) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [eval,atStep,drive]
    cases room : spent Raw.machine b c with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases effectAt Raw.machine (engine obs o) p f s c.live.stack with
      | error e => cases e <;> rfl
      | ok d =>
        cases typed : (engine obs o).shape p f d.data with
        | false => simp only [inspectStep,typed,Bool.false_and,Bool.false_eq_true,ite_false]; rfl
        | true =>
          simp only [inspectStep,typed,Bool.true_and,ite_true]
          cases (Raw.step Raw.machine p b d.advice c).status <;> cases d.result <;>
            simp only [ih,keep,decide_true,Option.isNone_none,Option.isNone_some,
              Bool.true_and,ite_true,Bool.false_eq_true,ite_false] <;>
            first | rfl | split <;> rfl

#print axioms splitRun

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
