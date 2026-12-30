import HostCellOptionDispatch
import HostTaskClockRenew

/-! Show that the installed listener driver really executes the
    selected branch. The host request used to provide a service may
    have a different tape, depth, clock and oracle from the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Mutex.Accept
variable {v : Mutex.Start} {minimum slice depth : Nat} {base : Mutex.Machine}

open Constructor
variable {service : HostBox.Request emptyObs} {worker : Raw.Budget}
    {z : Mutex.Start × Option Raw.Full.Value} {o : Heap.Oracle}

def Present (v : Mutex.Start) : Tasks.Kind → Prop
  | .atomic => (v.aux 14).isSome = true
  | .mutex => v.aux 14 = none ∧ (v.aux 9).isSome = true

theorem pass (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true)
    (rest : Mutex.Machine) (b : Raw.Budget) (p : Schema.Program) (o : Heap.Oracle) :
    (machine p b o rest).dispatch v = rest.dispatch v := by
  simp [machine,driver,Constructor.fallback,make,wrapper,selected ctrl check]

theorem dispatch (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true)
    (slots : Present v k) (enough : n < service.budget.steps)
    (ran : unwrap p service.budget v k = some z) (endAt : z.1.ctrl.ticks ≤ service.budget.steps) :
    (Clock.checkedMachine p service worker).dispatch v = Clock.finish z := by
  rw [Clock.checkedMachine,pass ctrl check]
  have room := unspent (b := service.budget) ctrl check enough
  have clean : Clock.publication p service.budget v = false := by
    simp [Clock.publication,room]
  have caller : v.ctrl.live.fid = 10 := by rw [ctrl];rfl
  have taken : Clock.option p service.budget v k = .proceed (Clock.finish z) := by
    simp [Clock.option,ran,Clock.bound,room,Nat.not_lt.mpr endAt]
  cases k with
  | atomic =>
    change (v.aux 14).isSome = true at slots
    simp [Clock.checkedTail,Clock.classify,caller,clean,slots,taken,Clock.Decision.action]
  | mutex =>
    obtain ⟨clear,yes⟩ := slots
    simp [Clock.checkedTail,Clock.classify,caller,clean,clear,yes,taken,Clock.Decision.action]

theorem scheduled {mode : Mode} (ok : Loaded p v) (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true)
    (slots : Present v k) (wide : 3 ≤ slice)
    (ran : unwrap p ⟨n+3,depth⟩ v k = some z) (endAt : z.1.ctrl.ticks ≤ n+3)
    (b : Raw.Budget) (o : Heap.Oracle) (service : HostBox.Request emptyObs)
    (minimum level : Nat) (worker : Raw.Budget) :
    let rest := Clock.renew p service minimum slice worker
    let d := route p level minimum slice worker rest mode
    (machine p b o d).dispatch v = Clock.finish z := by
  intro rest d
  rw [pass ctrl check]
  unfold d
  rw [atSwitch ctrl check mode]
  let input := Entry.recap service (Clock.allowedUntil minimum slice v)
  have time : n+3 ≤ input.budget.steps := by
    have le := (Clock.included v minimum slice).2
    rw [ctrl] at le
    change n + slice ≤ _ at le
    exact Nat.le_trans (Nat.add_le_add_left wide n) le
  change (Clock.checkedMachine p input worker).dispatch v = _
  apply dispatch ctrl check slots (by omega) _ (Nat.le_trans endAt time)
  rw [equalPath ok ctrl check time (show n+3 ≤ (Raw.Budget.mk (n+3) depth).steps from Nat.le_refl _)]
  exact ran

#print axioms pass
#print axioms dispatch
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
