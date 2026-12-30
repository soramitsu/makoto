import HostTaskClockRenewListener

/-! The selected continuation sees an input, without the host tape.
    Prove the same choice works on all tapes and all absolute step
    ceilings by varying only the original request's step component. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192


namespace Startup.Profiles
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)

/-- A fixed service observes the larger of the caller and service
    ceilings. A renewable service gets at least one tick per dispatch.
    Both share the same caller clock for entry and the same worker limit. -/
inductive Service where
  | fixed
  | renewable (extra : Nat)

def Service.driver (mode : Service) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (n minimum : Nat) (worker : Raw.Budget) : Mutex.Machine :=
  match mode with
  | .fixed => Clock.withService p a n minimum worker
  | .renewable extra => Clock.renew p a minimum (extra+1) worker

abbrev Policy := HostReserve.VC.Input → Heap.Oracle

variable {pick : Policy} {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {mode : Service} {worker : Raw.Budget} {minimum n : Nat} {a : HostReserve.VC.Input}
    {tape : Machine.Tape emptyObs} {s : Clock.Setup} {M : Meaning}

def caller (a : HostReserve.VC.Input) : Prop := a.fid = 10 ∧ a.args = []

def atStep (a : HostReserve.VC.Input) (n : Nat) :=
  {a with budget := {a.budget with steps := n}}

def selected (pick : Policy) (a : HostReserve.VC.Input) : Heap.Oracle := pick (atStep a 0)

def service (pick : Policy) (p : Schema.Program) (a : HostReserve.VC.Input) (minimum : Nat)
    (worker : Raw.Budget) (mode : Service) : Mutex.Machine :=
  mode.driver p (actual a (selected pick a) (inputsAt 1)) a.budget.steps minimum worker

def Uses (pick : Policy) (p : Schema.Program) (drivers : Drivers) (minimum : Nat) (worker : Raw.Budget) (mode : Service) : Prop :=
  ∀ a, caller a → a.budget.depth = 3 →
    drivers emptyObs a = service pick p a minimum worker mode

theorem sameChoice (use : Uses pick p drivers minimum worker mode) (entry : caller a)
    (depth : a.budget.depth = 3) (n : Nat) (rs : Machine.Tape emptyObs) :
    drivers emptyObs (atStep a n) =
      mode.driver p (actual a (selected pick a) rs) n minimum worker := by
  rw [use (atStep a n) entry depth]
  cases mode with
  | fixed => rfl
  | renewable =>
    simp only [service,Service.driver,Clock.renew,Clock.checkedMachine,
      machine,driver,Clock.checkedTail,Rounds.workerTail,Rounds.service,recap,actual,atStep,selected]
    <;> rfl

theorem chosen (use : Uses pick p drivers minimum worker mode) (entry : caller a)
    (depth : a.budget.depth = 3) (rs : Machine.Tape emptyObs) :
    drivers emptyObs a =
      mode.driver p (actual a (selected pick a) rs) a.budget.steps minimum worker := by
  exact sameChoice use entry depth a.budget.steps rs

theorem allClocks (ok : entryShape p = true) (slot : p.fns[10]? = some f)
    (all : ∀ i, @Coverage.Correct M bs p i drivers) (entry : caller a)
    (depth : a.budget.depth = 3) (use : Uses pick p drivers minimum worker mode) (n : Nat)
    (rs : Machine.Tape emptyObs) :
    let req := actual a (selected pick a) rs
    @Coverage.Result emptyObs M p (recap req n) f (mode.driver p req n minimum worker)
      true (Dispatch.read bs (recap req n)) := by
  letI : Meaning := M
  obtain ⟨_,params,pre,_,⟨code,body⟩,_⟩ := shape ok slot
  have legal : Static.Admissible p f [] := by constructor <;> simp [params]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  have useAll := sameChoice use entry depth n rs
  dsimp only
  rw [← useAll]
  obtain ⟨i,args,b,fuel,next,w,input⟩ := a
  obtain ⟨rfl,rfl⟩ := entry
  obtain ⟨_,_,_,result⟩ := (all next 10 f code slot body [] legal req input).1
    {b with steps := n} (by change 0 < b.depth; change b.depth = 3 at depth; omega)
    emptyObs w fuel
  exact result _ rs

#print axioms sameChoice
#print axioms chosen
#print axioms allClocks
end Startup.Profiles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
