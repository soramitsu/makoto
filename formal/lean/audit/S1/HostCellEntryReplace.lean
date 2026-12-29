import HostCellEntryStage

/-! Transfer a verified suffix after a fixed number of setup turns.
    Both drivers must reach the same full state. No projection of the
    pool, heap, saved frames or allocation history is permitted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Mutex.Accept
open Mutex.Accept.Joined (Fixed Finishes)
open HostReserve.VC.Package.Echo.Parent (emptyObs root)

variable {rest after : Driver obs} {j : Nat} {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

variable {chain : Mutex.Chain} {tape : Race.Tape} {r : Mutex.Table} {x : Choices.State}
    {m : Mutex.Machine}

theorem fixedSetup (first : Choices.Forced (Echo.run p o m) r n x) (j : Nat) :
    Fixed (Staged p f (original o) (Echo.choices p m) (Race.system p tape o)) n
      (j+n,.jobs (.running r)) (j,.jobs x) := by
  induction first generalizing j with
  | start => exact .here _
  | @step n v w _ only ih =>
    rw [show j+(n+1) = j+1+n by omega, Nat.add_comm n 1]
    refine (ih (j+1)).append (.go ?_ (.here _))
    intro y
    constructor
    · intro go
      cases go with
      | setup move => rw [(only _).mp move]
    · rintro rfl
      exact .setup ((only _).mpr rfl)

abbrev run (p : Schema.Program) (f : Func) (o : Heap.Oracle) (m : Mutex.Machine)
    (tape : Race.Tape) := Staged p f (original o) (Echo.choices p m) (Race.system p tape o)

theorem serviceTail {v : Choices.State}
    (done : Finishes (Joined.Step p f o tape) (.jobs v) n (.jobs x)) :
    Finishes (run p f o m tape) (0,.jobs v) n (0,.jobs x) := by
  induction n generalizing x with
  | zero =>
    cases done with
    | done stop =>
      refine .done ?_
      intro y go
      cases go with
      | service next => exact stop _ (.jobs next)
  | succ n ih =>
    cases done with
    | done stop =>
      refine .done ?_
      intro y go
      cases go with
      | service next => exact stop _ (.jobs next)
    | move can all =>
      obtain ⟨_,first⟩ := can
      cases first with
      | jobs step =>
        refine .move ⟨_,.service step⟩ ?_
        intro y go
        cases go with
        | service next => exact ih (all _ (.jobs next))

theorem replaceSetup {v : Choices.State}
    (front : Choices.Forced (Echo.run p o m) r n x)
    (prior : Choices.Forced (Race.system p tape o) r n x)
    (full : Finishes (Joined.Step p f o tape) (.jobs v) k (.jobs (.running r))) :
    Finishes (run p f o m tape) (0,.jobs v) k (n,.jobs (.running r)) := by
  obtain ⟨enough,tail⟩ := Joined.residual full (Joined.forcedPath prior).path
  have first := fixedSetup (f := f) (tape := tape) front 0
  rw [Nat.zero_add] at first
  have done := first.finish (serviceTail tail)
  rw [Nat.sub_add_cancel enough] at done
  exact done

#print axioms fixedSetup
#print axioms serviceTail
#print axioms replaceSetup

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
