import HostMixedOracle

/-! Recover both cell invariants and aligned lock operations from
    the actual entry and the successful six-step publication run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

open Rounds
variable {worker : Raw.Budget} {o : Heap.Oracle} {chain : Mutex.Chain}

theorem chainReady (seen : Entry.inspect bs = some (p,chain)) : Mutex.Ready p chain := by
  simp only [Entry.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at seen
  obtain ⟨_,_,parsed,_,_,rfl,rfl⟩ := seen
  simp only [Mutex.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at parsed
  obtain ⟨_,_,_,_,_,joined,rfl,rfl⟩ := parsed
  exact Mutex.joined joined

theorem installed (seen : Entry.inspect bs = some (p,chain))
    (mu : o 0 = true) (atom : o 1 = true) (worker : Raw.Budget) :
    Tasks.Reachable (selectedRun p worker o) (.running chain.firstPool)
      (.running (chain.finished o)) := by
  have path := (((Entry.exercised seen).2 o).2 (continuation p worker)).reached
  rw [Mutex.terminal,if_pos (Bool.and_eq_true_iff.mpr ⟨mu,atom⟩)] at path
  exact path

theorem cells (seen : Entry.inspect bs = some (p,chain)) (o : Heap.Oracle) :
    (∃ x y, Statistics (chain.finished o) x y) ∧ Counter (chain.finished o) 0 := by
  have valid := (Mutex.made (chainReady seen).first.first).stats
  refine ⟨?_,⟨Nat.lt_succ_self _,rfl⟩⟩
  have shape : ∃ x y, chain.first.change.value = EchoLock.stats x y := by
    unfold EchoLock.statsValue at valid
    split at valid
    · rename_i x y hit
      exact ⟨x,y,hit⟩
    · contradiction
  obtain ⟨x,y,eq⟩ := shape
  rw [eq] at valid
  refine ⟨x,y,by change 1 < (3 : Nat);decide,?_,valid⟩
  rw [← eq]
  rfl

theorem inventory (seen : Entry.inspect bs = some (p,chain))
    (mu : o 0 = true) (atom : o 1 = true) : Joint (chain.finished o) := by
  obtain ⟨_,log⟩ := logExists (installed seen mu atom root.budget)
  obtain ⟨stats,counter⟩ := cells seen o
  exact ⟨log.carryingOf (rules p root.budget o).1.pool (firstRoster chain.first.before),
    stats,0,counter⟩

theorem aligned (seen : Entry.inspect bs = some (p,chain))
    (mu : o 0 = true) (atom : o 1 = true) (worker : Raw.Budget) :
    Aligned (selectedRun p worker o) (chain.finished o) := by
  intro t path
  have start : Dispatch.start p (original o) = .handoff chain.first.before :=
    Dispatch.handoff.mpr (open_iff.mp (((Entry.exercised seen).2 o).1))
  have rest := Growth.append (installed seen mu atom worker) path
  exact (slotsFromHandoff (tag := 10) start (rules p worker o).2 rest).located
    (rules p worker o).1.cells

#print axioms chainReady
#print axioms installed
#print axioms cells
#print axioms inventory
#print axioms aligned
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
