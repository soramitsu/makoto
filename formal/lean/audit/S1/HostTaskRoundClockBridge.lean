import HostTaskRoundWitness
import HostTaskClockBound
import HostMixedBudget

/-! Test the residual obligation using the same declaration transcript
    and constructor trace. This is an exclusion for every family reporting
    a fault at this site. The diagnosis alone cannot establish safety. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

open Coverage (Drivers)
open Coverage.Transcript (echo)
variable {d₀ : Request} {drivers : Drivers} {why : Raw.Full.Fault}

def timedEntry (bs : List UInt8) : Option (Schema.Program × Mutex.Start × Request) := do
  let p ← echo bs
  guard (Coverage.Transcript.Startup.check p)
  Coverage.Clock.inspect bs

theorem fromTimed (ok : timedEntry bs = some (p,q,d₀)) :
    echo bs = some p ∧ Coverage.Transcript.Startup.check p = true ∧
    Coverage.Clock.Cut bs p q d₀ := by
  simp only [timedEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨prog,seen,_,ready,trace⟩ := ok
  have h := Coverage.Clock.checked trace
  have same := (Coverage.Transcript.checked seen).1.symm.trans h.decoded
  obtain rfl := Option.some.inj same
  exact ⟨seen,ready,h⟩

def Refused (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  (¬ Coverage.Transcript.Certified bs p drivers) ∧ (¬ Coverage.Transcript.Obligations p drivers) ∧
    ∀ m, ¬ @Coverage.Transcript.Startup.Active m p drivers

theorem timedFailure (ok : timedEntry bs = some (p,q,d₀))
    (bad : (drivers emptyObs Coverage.Clock.input).dispatch (Coverage.Clock.after p q d₀)
      = .fault why) : Refused bs p drivers := by
  obtain ⟨seen,ready,h⟩ := fromTimed ok
  have no := cannotCertify (input := Coverage.Clock.input) (o := grant)
    (tape := Coverage.EchoLimit.fixedInput.tape) (drivers := drivers) (why := why)
    seen rfl rfl (by decide) (h.failed bad)
  exact ⟨no.1,no.2,fun _ active => no.2 ((Coverage.Transcript.Startup.residual seen ready).mpr active)⟩

theorem timedOriginal (ok : timedEntry bs = some (p,q,d₀)) (drivers : Drivers)
    (uses : drivers emptyObs Coverage.Clock.input = workerTail p Coverage.Clock.packet root.budget) :
    Refused bs p drivers := by
  apply timedFailure (why := .invalid) ok
  rw [uses]
  exact (fromTimed ok).2.2.old

theorem timedChecked (ok : timedEntry bs = some (p,q,d₀)) (drivers : Drivers)
    (uses : drivers emptyObs Coverage.Clock.input =
      Coverage.Clock.checkedTail p Coverage.Clock.packet worker) :
    Refused bs p drivers := by
  apply timedFailure (why := .limit) ok
  rw [uses]
  exact (fromTimed ok).2.2.limit worker


#print axioms fromTimed
#print axioms timedFailure
#print axioms timedOriginal
#print axioms timedChecked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
