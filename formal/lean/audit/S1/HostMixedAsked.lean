import HostMixedPending

/-! The outer constructor wrapper is the only instruction which
    observes the actual allocation oracle. Compare only answers that
    are requested along the common schedule, retaining all other
    choices and the original clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


def Agree (p : Schema.Program) (b : Raw.Budget) (o u : Heap.Oracle) (q : Mutex.Start) :=
  ∀ w, wrapper p b q = some w → u q.data.next = o q.data.next

theorem again (hit : wrapper p b q = some w) (u : Heap.Oracle) (rest : Mutex.Machine) :
    (machine p b u rest).dispatch q = .next (Constructor.result p b q w u) := by
  simp only [machine,driver,Constructor.fallback,exclusive (verified hit),hit]

theorem consistent (same : Agree p b o u q) (rest : Mutex.Machine) :
    (machine p b u rest).dispatch q = (machine p b o rest).dispatch q := by
  cases site : wrapper p b q with
  | some w =>
    rw [again site,again site]
    simp only [Constructor.result,published,same w site]
  | none =>
    simp only [machine,driver,Constructor.fallback,site]

theorem discrepancy (diff : ¬ Agree p b o u q) :
    ∃ w, wrapper p b q = some w ∧ u q.data.next ≠ o q.data.next := by
  cases site : wrapper p b q with
  | none => exact False.elim (diff (fun _ h => by rw [site] at h; contradiction))
  | some w => exact ⟨w,rfl,fun eq => diff (fun _ _ => eq)⟩

theorem transfer {act : Mutex.Act} (equal : m.wrap = d.wrap)
    (fire : Tasks.Fire m r i tag act z) : Tasks.Fire d r i tag act z := by
  cases fire with
  | next => exact .next
  | host ok => exact .host ok
  | fault => exact .fault
  | exit main => exact .exit main
  | finish worker => exact .finish worker
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join done => exact .join done
  | newCell => exact .newCell
  | intoInner found => exact .intoInner found
  | withLock found ran => exact .withLock found ran
  | lockFault found ran => exact .lockFault found ran
  | atomic found => rw [equal]; exact .atomic found

inductive Common (p : Schema.Program) (b : Raw.Budget) (o u : Heap.Oracle)
    (rest : Mutex.Machine) (start : PoolState emptyObs) : PoolState emptyObs → Prop where
  | first : Common p b o u rest start start
  | step {r : Mutex.Table} {i tag : Nat} {q : Mutex.Start} {z : PoolState emptyObs}
      (prior : Common p b o u rest start (.running r))
      (live : r.tasks.read i = some (.live tag q)) (same : Agree p b o u q)
      (fire : Tasks.Fire (machine p b u rest) r i tag ((machine p b u rest).dispatch q) z) :
      Common p b o u rest start z

theorem Common.both (h : Common p b o u rest start z) :
    Tasks.Reachable (machine p b o rest) start z ∧
      Tasks.Reachable (machine p b u rest) start z := by
  induction h with
  | first => exact ⟨.refl,.refl⟩
  | step _ live same fire ih =>
    refine ⟨.step ih.1 (.schedule live ?_),.step ih.2 (.schedule live fire)⟩
    rw [← consistent same rest]
    exact transfer (m := machine p b u rest) (d := machine p b o rest) rfl fire

#print axioms again
#print axioms consistent
#print axioms discrepancy
#print axioms transfer
#print axioms Common.both
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
