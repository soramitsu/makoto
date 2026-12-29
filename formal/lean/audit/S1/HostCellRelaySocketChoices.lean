import HostCellRelaySocketMachine

/-! Check both possible replies before using the complete choice
    table. The same machine runs the grant and refusal branches,
    including either order of the worker and parent actions. -/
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
variable {deny accept : Post.Config}

def branches (p : Schema.Program) (z : Start) : Option (Post.Config × Post.Config) := do
  guard (z.ctrl.live.fid == 10)
  let (deny,_) ← Post.validate p z (Post.selected false)
  let (accept,_) ← Post.validate p z (Post.selected true)
  return (deny,accept)

theorem branchData (valid : branches p z = some (deny,accept)) :
    z.ctrl.live.fid = 10 ∧
    (∃ last, Post.validate p z (Post.selected false) = some (deny,last)) ∧
    (∃ last, Post.validate p z (Post.selected true) = some (accept,last)) := by
  simp only [branches,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    beq_iff_eq,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at valid
  obtain ⟨_,fid,_,_,first,_,_,second,rfl,rfl⟩ := valid
  exact ⟨fid,⟨_,first⟩,⟨_,second⟩⟩

theorem recheck (p : Schema.Program) (z : Start) (rs : Race.Tape) :
    branches p (later z rs) = branches p z := rfl

theorem choices [Meaning] (point : EchoStart.Worker p g body sp)
    (both : (o 0 && o 1) = true) (solo : Choices.Solo a u) (size : a.tasks.next = 2)
    (h : Parent p u z x) (valid : branches p z = some (deny,accept))
    (issued : Issued p f decl u z x)
    (launch : Relay.dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned x 0)
      35 14 captures 7 (echo cells x 0) root.budget z = some (child,w))
    (d : Child.Dispatch p g body z root.budget cells x 0 child w) (b : Raw.Budget) :
    Choices.Exhaustive (system p o b) a z child w deny accept (Continuous.Rounds.action p b) := by
  obtain ⟨_,⟨_,no⟩,⟨_,yes⟩⟩ := branchData valid
  obtain ⟨made,entered,run⟩ := boundChild issued.received point launch
  have spawn := h.spawn yes issued both run b
  have pos := (remembered h.frame h.free h.cursor h.ok).2.2.2.1
  have count := (cursor made).trans ((congrArg (·.next) h.same.2.1).trans h.cursor)
  have start := call d (entering point d entered count pos) o b
  have tick : 0 < w.ctrl.ticks := by
    obtain ⟨_,_,_,_,_,_,_,atW,_⟩ := d.controls
    rw [atW]
    exact Nat.zero_lt_succ _
  have live := Relay.delivered point d
  have next : (system p o b).dispatch w = Continuous.Rounds.action p b w := by
    rw [continued live tick,mixed]
    simp only [live.held]
    rfl
  have pair := solo.fork size z child
  have alone := solo.resume (Mutex.Accept.back z none)
  obtain ⟨dn,stopN⟩ := h.parent no a o b
  obtain ⟨up,stopY⟩ := h.parent yes a o b
  exact ⟨solo.row spawn,alone.row dn,(alone.resume _).row stopN,
    pair.row up start,(pair.left _).row stopY start,(pair.right _).row up next,
    ((pair.left _).right _).row stopY next⟩

#print axioms branchData
#print axioms recheck
#print axioms choices
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
