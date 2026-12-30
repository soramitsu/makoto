import HostCellRelaySocketLaunch

/-! One scheduler for the checked grant or refusal, reply conversion
    and worker service. The first child turn is the closure call.
    The parent uses its remaining Core ticks to convert the task id. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule EchoParent
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State} {body : EchoStart.Body} {sp : Span} {x : Int}
    {decl : Out} {log : Constructor.Entry.Transcript.Log}
variable {stop last : Post.Config} {yes : Bool}

def action (p : Schema.Program) (o : Heap.Oracle) (b : Raw.Budget) (q : Start) : Mutex.Act :=
  if (q.aux 1).isSome then
    if q.ctrl.ticks == 0 then
      match enter p q with
      | some w => .next w
      | none => .fault .invalid
    else Continuous.Rounds.action p b q
  else if spent Raw.machine root.budget q.ctrl then .fault .limit
  else if q.ctrl.ticks == 62 then
    match convert p q with
    | some v => .next v
    | none => .fault .invalid
  else Mutex.Accept.dispatch (offer p o) q

def system (p : Schema.Program) (o : Heap.Oracle) (b : Raw.Budget) : Mutex.Machine :=
  {mixed p b with dispatch := action p o b}

private theorem time (q : Start) (low : q.ctrl.ticks < root.budget.steps) :
    spent Raw.machine root.budget q.ctrl = false := by
  unfold spent
  split <;> simp [Nat.not_le.mpr low]

theorem Parent.spawn [Meaning] (h : Parent p u z x)
    (valid : Post.validate p z (Post.selected yes) = some (stop,last))
    (issued : Issued p f decl u z x) (both : (o 0 && o 1) = true)
    (run : Relay.run p (request cells x 0) 4 7 (echo cells x 0) root.budget z =
      some (child,w)) (b : Raw.Budget) :
    (system p o b).dispatch u = .spawn 14 child (Mutex.Accept.back z) := by
  have ticks := (remembered h.frame h.free h.cursor h.ok).2.2.2.2
  have room := time u (by rw [ticks]; decide)
  have clear : u.aux 1 = none := by rw [h.frame]; rfl
  simp [system,action,clear,ticks,room,Mutex.Accept.dispatch,h.offered valid issued both run]

theorem Parent.parent (h : Parent p u z x)
    (valid : Post.validate p z (Post.selected yes) = some (stop,last))
    (a : Table) (o : Heap.Oracle) (b : Raw.Budget) :
    let q := Mutex.Accept.back z (Post.selected yes)
    let t := Post.suspended z (Post.selected yes) stop
    (system p o b).dispatch q = .next t ∧ (system p o b).dispatch t = .fault .limit := by
  intro q t
  obtain ⟨act,path⟩ := h.converted valid a
  have ticks : q.ctrl.ticks = 62 := h.same.2.2
  have room := time q (by rw [ticks]; decide)
  have clear : q.aux 1 = none := by
    unfold q Mutex.Accept.back
    rw [h.same.1];rfl
  have after : t.aux 1 = none := by cases yes <;> rfl
  have spentAt : spent Raw.machine root.budget t.ctrl = true := path.spent
  have move : convert p q = some t := act
  simp [system,action,clear,ticks,room,move,after,spentAt]

theorem call (d : Child.Dispatch p g body z root.budget cells x 0 child w)
    (entered : enter p child = some w) (o : Heap.Oracle) (b : Raw.Budget) :
    (system p o b).dispatch child = .next w := by
  obtain ⟨_,_,_,_,_,_,atStart,_⟩ := d.controls
  have ticks : child.ctrl.ticks = 0 := by rw [atStart];rfl
  have present : (child.aux 1).isSome = true := by rw [d.held.1]; rfl
  simp [system,action,present,ticks,entered]

theorem continued (watch : Guarded p f k cells w)
    (ticked : 0 < w.ctrl.ticks) (o : Heap.Oracle) (b : Raw.Budget) :
    (system p o b).dispatch w = (mixed p b).dispatch w := by
  have present : (w.aux 1).isSome = true := by rw [watch.held]; rfl
  simp [system,mixed,action,present,Nat.ne_of_gt ticked]

#print axioms Parent.spawn
#print axioms Parent.parent
#print axioms call
#print axioms continued
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
