import HostMixedPinned

/-! Once the reference suffix is quiet the reachable states and
    the step relation on them are identical under every sequence of
    allocation answers. This includes exits, lock faults and limits. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {a : HostBox.Request emptyObs} {r t : Mutex.Table}
    {m : Mutex.Machine} {q v : Mutex.Start} {w : Wrap} {worker : Raw.Budget}
    {minimum slice : Nat} {u : Heap.Oracle} {z y : PoolState emptyObs}

def sameRows (m d : Mutex.Machine) (t : Mutex.Table) : Prop :=
  m.wrap = d.wrap ∧ ∀ r, Tasks.Reachable m (.running t) (.running r) →
    ∀ i tag q, r.tasks.read i = some (.live tag q) → m.dispatch q = d.dispatch q

variable {d : Mutex.Machine}

theorem Quiet.rows (pos : 0 < slice)
    (h : Quiet p a (Clock.renew p a minimum slice worker) t) (u : Heap.Oracle) (n : Nat) :
    let m := Clock.renew p a minimum slice worker
    sameRows m (machine p (recap a n).budget u m) t := by
  dsimp only
  refine ⟨rfl,?_⟩
  intro r path i tag q live
  have same : Agree p (recap a n).budget a.oracle u q :=
    fun w hit => False.elim (h.noQuery path live n w hit)
  exact ((consistent same _).trans (Clock.activeDispatch pos n minimum p a worker q)).symm

theorem sameRows.steps (h : sameRows m d t) (path : Tasks.Reachable m (.running t) y) :
    Tasks.Step m y z ↔ Tasks.Step d y z := by
  constructor
  · intro move
    cases move with
    | schedule live fire =>
      apply Tasks.Step.schedule live
      rw [← h.2 _ path _ _ _ live]
      exact transfer h.1 fire
  intro move
  cases move with
  | schedule live fire =>
    apply Tasks.Step.schedule live
    rw [h.2 _ path _ _ _ live]
    exact transfer h.1.symm fire

theorem sameRows.reach (h : sameRows m d t) :
    Tasks.Reachable m (.running t) z ↔ Tasks.Reachable d (.running t) z := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | step prior move ih => exact .step ih ((h.steps prior).mp move)
  intro path
  induction path with
  | refl => exact .refl
  | step _ move ih => exact .step ih ((h.steps ih).mpr move)

theorem sameRows.safe (h : sameRows m d t) :
    After m (.running t) (JobSafe m) ↔ After d (.running t) (JobSafe d) := by
  constructor
  · intro safe z path
    have earlier := h.reach.mpr path
    have live := safe z earlier
    refine ⟨live.1,?_⟩
    intro r run
    obtain ⟨y,step⟩ := live.2 r run
    exact ⟨y,(h.steps earlier).mp step⟩
  intro safe z path
  have live := safe z (h.reach.mp path)
  refine ⟨live.1,?_⟩
  intro r run
  obtain ⟨y,step⟩ := live.2 r run
  exact ⟨y,(h.steps path).mpr step⟩

theorem allAllocations (pos : 0 < slice)
    (pin : Pinned (Clock.renew p a minimum slice worker) t k) :
    let m := Clock.renew p a minimum slice worker
    (∀ n u, let d := machine p (recap a n).budget u m
      After d (.running t) (JobSafe d)) ↔ After m (.running t) (JobSafe m) := by
  have quiet := pin.stable.quiet pos
  constructor
  · intro all
    exact (quiet.rows pos a.oracle 0).safe.mpr (all 0 a.oracle)
  intro safe n u
  exact (quiet.rows pos u n).safe.mp safe

#print axioms Quiet.rows
#print axioms sameRows.steps
#print axioms sameRows.reach
#print axioms sameRows.safe
#print axioms allAllocations
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
