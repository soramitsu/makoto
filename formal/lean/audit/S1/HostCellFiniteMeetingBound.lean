import HostCellFiniteMeetingStep

/-! Exhaust all enabled scheduler moves until the first resumed
    instruction. This bound counts task selections, independently
    of the raw tick allowance. There is no fairness premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

variable {now : Nat} {cancel timeout : Int} {m m' : Cooperative.Meta Raw.Full.Value}
    {phase : Phase} {outs : Cooperative.Codes Raw.Full.Value}

open Joined (Finishes Path)

theorem converges (job : Park.Worker p f s g w r)
    (site : Park.park p b u = some (saved p b u))
    (wake : Park.Delivery p b u w now cancel timeout) :
    let move := Step p f b now (codes cancel timeout)
    let goal := result p b r u
    Finishes move goal 3 (start r u) ∧ Path move (start r u) 2 goal ∧
      Path move (start r u) 3 goal := by
  intro move goal
  have first : move (start r u) (credit r u) := ⟨.worker,(post job wake.before).1⟩
  have block : move (start r u) (asleep p b r u) := ⟨.parent,pause site wake⟩
  have late : move (asleep p b r u) (pending p b r u) := ⟨.worker,(post job wake.after).1⟩
  have early : move (credit r u) goal := ⟨.parent,redeem site wake⟩
  have endAt : move (pending p b r u) goal := ⟨.parent,consume wake⟩
  have stop : ∀ y, ¬move goal y := by
    rintro y ⟨i,yes⟩
    cases i with
    | parent => rw [turn,stopped] at yes; contradiction
    | worker => dsimp only [goal] at yes; rw [turn,result,noReplay] at yes; contradiction
  have quick : Finishes move goal 2 (credit r u) := by
    refine .move ⟨_,early⟩ ?_
    rintro y ⟨i,h⟩
    cases i with
    | parent =>
      rw [turn,redeem site wake] at h
      cases h
      exact .done stop
    | worker => rw [turn,credit,noReplay] at h; contradiction
  have awaken : Finishes move goal 1 (pending p b r u) := by
    refine .move ⟨_,endAt⟩ ?_
    rintro y ⟨i,h⟩
    cases i with
    | parent =>
      rw [turn,consume wake] at h
      cases h
      exact .done stop
    | worker => rw [turn,pending,noReplay] at h; contradiction
  have slow : Finishes move goal 2 (asleep p b r u) := by
    refine .move ⟨_,late⟩ ?_
    rintro y ⟨i,h⟩
    cases i with
    | parent => rw [turn,waitOnly] at h; contradiction
    | worker =>
      rw [turn,asleep,(post job wake.after).1] at h
      cases h
      exact awaken
  refine ⟨.move ⟨_,first⟩ ?_,.more (.more .here first) early,
    .more (.more (.more .here block) late) endAt⟩
  rintro y ⟨i,h⟩
  cases i with
  | parent =>
    rw [turn,pause site wake] at h
    cases h
    exact slow
  | worker =>
    rw [turn,start,(post job wake.before).1] at h
    cases h
    exact quick

#print axioms converges

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
