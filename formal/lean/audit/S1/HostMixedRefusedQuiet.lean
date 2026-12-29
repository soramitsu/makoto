import HostMixedRefusedAlternative

/-! To use a single post-launch service, show that no live
    wrapper can observe a later oracle entry. The condition is only
    on reachable tables of the selected service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 1600000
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
variable {minimum slice : Nat}

def Silent (p : Schema.Program) (m : Mutex.Machine) (s : Clock.Setup) (b : Raw.Budget) : Prop :=
  ∀ r, Tasks.Reachable m (.running (Guard.launch s)) (.running r) →
    ∀ j tag v, r.tasks.read j = some (.live tag v) → ∀ w, wrapper p b v ≠ some w

theorem silentFromSlots (scope : inspect p = true)
    (absent : ∀ r, Tasks.Reachable m (.running (Guard.launch s)) (.running r) →
      ∀ j tag v, r.tasks.read j = some (.live tag v) → ∀ w, ¬ Source v w) :
    Silent p m s b := by
  intro r path j t v live w hit
  exact absent r path j t v live w (source scope hit)

theorem selectedAfter (h : Clock.Ready bs p a s) (pos : 0 < slice)
    (after : Suffixes p a s minimum slice worker i) :
    let m := Clock.renew p a minimum slice worker
    After m (.running (Guard.launch s)) (JobSafe m) := by
  have got := after a.oracle ((accepted h i a.oracle).mp ⟨.inr rfl,.inr rfl⟩)
  dsimp only [alternate] at got
  rw [Clock.activeEntry pos] at got
  exact got

theorem quiet (h : Clock.Ready bs p a s) (pos : 0 < slice)
    (silent : Silent p (Clock.renew p a minimum slice worker) s (recap a i).budget) :
    let m := Clock.renew p a minimum slice worker
    Suffixes p a s minimum slice worker i ↔
      After m (.running (Guard.launch s)) (JobSafe m) := by
  refine ⟨selectedAfter h pos,?_⟩
  intro safe u _
  let m := Clock.renew p a minimum slice worker
  have eq : machine p (recap a i).budget a.oracle m = m :=
    Clock.activeEntry pos i minimum p a worker
  have base : After (machine p (recap a i).budget a.oracle m) (.running (Guard.launch s))
      (JobSafe (machine p (recap a i).budget a.oracle m)) := by rw [eq];exact safe
  apply (firstDifference (u := u) base).mpr
  intro r j t v w prior live hit _
  have path := prior.both.1
  rw [eq] at path
  exact False.elim (silent r path j t v live w hit)

#print axioms silentFromSlots
#print axioms selectedAfter
#print axioms quiet

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
