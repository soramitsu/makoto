import HostTypedDetachLaunch
import HostTypedDetachRoute

/-! Both cursor representations run the same data. The original step
    limit traps on the entire extension, even in the granted branch.
    The live state at 64 may instead be continued with two more ticks. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

open HostLive.StaticFlow.Worker.Joint.Single (cells)
variable {s : Mutex.Chain} {o : Heap.Oracle} {header launch z child : Start}
    {stop final : Post.Config} {yes : Bool}

def released (yes : Bool) : Mode := if yes then .detached else .denied

variable [DecidableEq V]

def Both (p : Schema.Program) (b : Raw.Budget) (codes : Codes V)
    (start : System Raw.Window V) (answers : List (Network.Answer V))
    (target : System Raw.Window V) : Prop :=
  run Raw.machine p b codes start answers = target ∧
  run Raw.source p b codes (observe Raw.machine start) answers = observe Raw.machine target

theorem both {start target : System Raw.Window V} {answers : List (Network.Answer V)}
    (eq : run Raw.machine p b codes start answers = target) : Both p b codes start answers target :=
  ⟨eq,by rw [← Network.execution,eq]⟩

def Run (p : Schema.Program) (launch z child : Start) (stop final : Post.Config)
    (yes : Bool) (x : Context V) (codes : Codes V) (v : V) : Prop :=
  let j := Post.selected yes
  let start := x.state child.ctrl .start launch.ctrl
  let issued := x.state child.ctrl (result yes) z.ctrl
  let mid := x.state child.ctrl (result yes) stop
  let done := x.state child.ctrl (released yes) final
  let later := afterAnswers v j (Post.later j)
  Both p root.budget codes start (launchAnswers v yes) issued ∧
  Both p root.budget codes issued (afterAnswers v j (Post.before j)) mid ∧
  (∃ stopped, Both p root.budget codes mid later stopped ∧
    stopped.pool = {x.pool (result yes) 65 with stop := .fault .steps}) ∧
  Both p Post.longer codes mid later done

theorem checkedChild (h : Scheduled p o s header launch z child) :
    Raw.beginAt Raw.machine p 14 = some child.ctrl ∧
    child = Child.root root.budget z cells 1 0 child.ctrl ∧
    Raw.Full.Calls.shape p child.data.host.calls = true := by
  have made := h.worker
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Calls.guarded,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,ctrl,entry,_,shape,rfl⟩ := made
  exact ⟨entry,rfl,shape⟩

theorem replay (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (stop,final))
    (x : Context V) (codes : Codes V) (v : V) : Run p launch z child stop final yes x codes v := by
  simp only [Post.validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨_,⟨cert,_⟩,checked⟩ := ok
  have path := Post.checked checked
  have held : result yes = .pending → yes = true := by cases yes <;> simp [result]
  refine ⟨both (launched x v yes cert h.checked (checkedChild h).1),
    both (routed x v cert path.first (by cases yes <;> rfl) held),?_,
    both (routed x v cert path.extended (by cases yes <;> rfl) held)⟩
  let j := Post.selected yes
  let mid := x.state child.ctrl (result yes) stop
  let first := afterAnswer v j (Post.nextSite j)
  let bad := tick Raw.machine p root.budget codes mid first
  have halt : bad.pool = {x.pool (result yes) 65 with stop := .fault .steps} :=
    exhausted x v cert path child.ctrl
  have dead : bad.pool.stop ≠ .live := by rw [halt]; intro held; cases held
  have seq : afterAnswers v j (Post.later j) = first :: (afterAnswers v j (Post.later j)).tail := by
    cases yes <;> rfl
  refine ⟨bad,both ?_,halt⟩
  change run Raw.machine p root.budget codes mid (afterAnswers v j (Post.later j)) = bad
  rw [seq]
  exact Network.stopped _ _ _ _ _ _ dead

#print axioms checkedChild
#print axioms replay
end Makoto.S1.Cooperative.Network.Typed.Detach
