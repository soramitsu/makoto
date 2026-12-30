import HostMixedShallowCall

/-! Lifting a stack limit leaves the selected host reply, allocation
    cursor, stock and world intact. Check the two mixed declaration
    conditions used by the one-step control comparison. -/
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

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

def checked (p : Schema.Program) :=
  verified p && HostReserve.Bridge.declarations p && GateRaw.Drive.bodyless p

theorem facts (ok : checked p = true) :
    verified p = true ∧ Reader.plain p = true ∧ HostReserve.Bridge.declarations p = true ∧
      GateRaw.Drive.bodyless p = true := by
  simp only [checked,Bool.and_eq_true] at ok
  have test := (Bool.and_eq_true_iff.mp (required ok.1.1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  exact ⟨ok.1.1,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).1,ok.1.2,ok.2⟩

def raised (l : HostBox.Memory obs) :=
  {l with host := {l.host with calls := boost 1 l.host.calls}}

def lower (l : HostBox.Memory obs) :=
  {l with host := {l.host with calls := trim l.host.calls}}

def room (l : HostBox.Memory obs) := l.host.calls.room

theorem increase (pos : room l ≠ 0) : raised (lower l) = l := by
  change l.host.calls.room ≠ 0 at pos
  simp [raised,lower,trim,boost,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pos)]

theorem decrease (l : HostBox.Memory obs) : lower (raised l) = l := by
  simp [lower,raised,boost,trim]

def reduceChange (a : HostBox.Change obs) := {a with data := lower a.data}
def mixed (e : X (HostBox.Change obs)) :=
  project (fun a => room a.data) reduceChange e

private theorem ordinary (l : HostBox.Memory obs) (a : X Calls.Change) :
    HostBox.ordinary l (Machine.ordinary l.host (output a)) =
      mixed (HostBox.ordinary (raised l) (Machine.ordinary (raised l).host a)) := by
  cases a with
  | error => rfl
  | ok r =>
    simp only [output,project,mixed,Machine.ordinary,HostBox.ordinary,room]
    by_cases pos : r.data.room = 0 <;> simp only [pos,if_true,if_false] <;> rfl

theorem operation (ok : Reader.plain p = true) (op : StmtKind) :
    HostReserve.perform o p l op = mixed (HostReserve.perform o p (raised l) op) := by
  have skip := unmarked ok op
  simp only [HostReserve.perform,skip.1,Bool.false_eq_true,if_false,HostBox.perform,skip.2]
  by_cases host : Machine.marked p op = true
  · have eq : Machine.check p (raised l).host.calls op = Machine.check p l.host.calls op := rfl
    simp only [Machine.perform,host,ite_true,eq]
    cases Machine.check p l.host.calls op with
    | none => rfl
    | some pair =>
      obtain ⟨g,site⟩ := pair
      simp only [raised,boost]
      cases HostLive.step p g op obs l.host.calls.live.store l.host.world
        (l.host.tape 0 site).val <;>
          simp [HostBox.ordinary,mixed,project,room,reduceChange,lower,trim,Machine.put]
  simp only [Machine.perform,if_neg host]
  rw [performed (m := l.host.calls)]
  exact ordinary _ _

theorem effect (ok : Reader.plain p = true) (stack : Raw.Spine Raw.Window) :
    effectAt Raw.machine (engine obs o) p f l stack =
      mixed (effectAt Raw.machine (engine obs o) p f (raised l) stack) := by
  match stack with
  | [] => rfl
  | .block w :: _ =>
    rw [effectAt,effectAt]
    cases Raw.machine.fetch w with
    | none => simp [mixed,project,room,reduceChange,raised,lower,trim,boost]
    | some pair => exact operation ok _
  | .loop loop .head _ :: _ =>
    change HostBox.ordinary l (Machine.ordinary l.host (Calls.branch l.host.calls loop.cond)) = _
    rw [branch]
    exact ordinary _ _
  | .loop _ .top _ :: _ | .loop _ .body _ :: _ =>
    simp [effectAt,mixed,project,room,reduceChange,raised,lower,trim,boost]

#print axioms facts
#print axioms increase
#print axioms decrease
#print axioms operation
#print axioms effect
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
