import HostMixedAsked

/-! An alternative allocator need only prove the safety of each
    first differing successor. The shared prefix already has progress
    and cannot suffer a new fault before that response. -/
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


def Differences (p : Schema.Program) (b : Raw.Budget) (o u : Heap.Oracle)
    (rest : Mutex.Machine) (start : PoolState emptyObs) : Prop :=
  ∀ r i tag q w, Common p b o u rest start (.running r) →
    r.tasks.read i = some (.live tag q) → wrapper p b q = some w →
    u q.data.next ≠ o q.data.next →
      let run := machine p b u rest
      After run (.running (r.resume i tag (Constructor.result p b q w u))) (JobSafe run)

theorem possible (rest : Mutex.Machine) (u : Heap.Oracle) (step : Tasks.Step (machine p b o rest) x z) :
    ∃ y, Tasks.Step (machine p b u rest) x y := by
  cases step with
  | @schedule r i tag q y live fire =>
    by_cases same : Agree p b o u q
    · refine ⟨z,.schedule live ?_⟩
      rw [consistent same rest]
      exact transfer (m := machine p b o rest) (d := machine p b u rest) rfl fire
    obtain ⟨w,site,_⟩ := discrepancy same
    refine ⟨.running (r.resume i tag (Constructor.result p b q w u)),.schedule live ?_⟩
    rw [again site]
    exact .next

theorem trace (care : Differences p b o u rest start)
    (path : Tasks.Reachable (machine p b u rest) start z) :
    Common p b o u rest start z ∨ After (machine p b u rest) z (JobSafe (machine p b u rest)) := by
  induction path with
  | refl => exact .inl .first
  | step _ go ih =>
    rcases ih with prior | paid
    · cases go with
      | @schedule r i tag q y live fire =>
        by_cases same : Agree p b o u q
        · exact .inl (.step prior live same fire)
        obtain ⟨w,site,diff⟩ := discrepancy same
        rw [again site] at fire
        cases fire
        exact .inr (care r i tag q w prior live site diff)
    exact .inr (later (.step .refl go) paid)

theorem firstDifference
    (selected : After (machine p b o rest) start (JobSafe (machine p b o rest))) :
    After (machine p b u rest) start (JobSafe (machine p b u rest)) ↔
      Differences p b o u rest start := by
  constructor
  · intro all r i tag q w prior live site _
    apply later _ all
    exact .step prior.both.2 (.schedule live (by rw [again site]; exact .next))
  intro pay z path
  rcases trace pay path with prior | safe
  · have old := selected _ prior.both.1
    refine ⟨old.1,?_⟩
    intro r atPool
    obtain ⟨_,go⟩ := old.2 r atPool
    exact possible rest u go
  exact safe _ .refl

#print axioms possible
#print axioms trace
#print axioms firstDifference
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
