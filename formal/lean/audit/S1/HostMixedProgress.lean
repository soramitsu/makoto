import HostMixedSetup

/-! A parent without ensures needs progress and absence of faults on
    the scheduler suffix. This statement is independent of any meaning. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {obs : Machine.Obs} {a : HostBox.Request obs} {rest : Driver obs}
    {z : PoolState obs} {chain : Mutex.Chain} {o : Heap.Oracle} {next : Mutex.Machine}

def JobSafe (m : Driver obs) (z : PoolState obs) : Prop :=
  (∀ why, z ≠ .fault why) ∧ ∀ r, z = .running r → ∃ y, Tasks.Step m z y

theorem progress [Meaning] (out : f.ensures = []) :
    job p f a rest z ↔ JobSafe (machine p a.budget a.oracle rest) z := by
  constructor
  · intro safe
    refine ⟨fun why eq => safe.2.1 why (congrArg Phase.jobs eq),?_⟩
    rintro r rfl
    apply Classical.byContradiction
    intro none
    have stuck : ∀ y, ¬ Entry.Step p f a rest (.jobs (.running r)) y := by
      intro y move
      cases move with
      | jobs go => exact none ⟨_,go⟩
    obtain ⟨v,impossible⟩ := safe.2.2.1.mp stuck
    cases impossible
  · intro live
    cases z with
    | fault why => exact False.elim (live.1 why rfl)
    | running r =>
      obtain ⟨y,go⟩ := live.2 r rfl
      exact continues go
    | exit v => exact denied out a p rest v _ .refl

def PendingJobs (p : Schema.Program) (chain : Mutex.Chain) (rest : Mutex.Machine) : Prop :=
  ∀ o : Heap.Oracle, o 0 = true → o 1 = true →
    let m := Constructor.Echo.run p o rest
    After m (.running (chain.finished o)) (JobSafe m)

theorem iffPendingJobs [Meaning] (started : Entry.inspect bs = some (p,chain))
    (dec : Raw.decodeAll bs = some p) (slot : p.fns[10]? = some f) (out : f.ensures = []) :
    (∀ o : Heap.Oracle,
      Service.Correct p (original o) f (Constructor.Echo.choices p next)
        (Dispatch.read bs (original o))) ↔ PendingJobs p chain next := by
  constructor
  · intro safe o mu atom
    dsimp only
    intro z path
    have later := (setup started dec slot out).mp (safe o) mu atom
    exact (progress (a := original o) (p := p)
      (rest := Constructor.Echo.choices p next) out).mp (later z path)
  · intro safe o
    apply (setup started dec slot out).mpr
    intro mu atom z path
    exact (progress (a := original o) (p := p)
      (rest := Constructor.Echo.choices p next) out).mpr (safe o mu atom z path)

#print axioms progress
#print axioms iffPendingJobs
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
