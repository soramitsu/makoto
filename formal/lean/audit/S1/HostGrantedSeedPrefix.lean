import HostGrantedSeedDeterministic

/-! Account for arbitrary running cuts, including a halt during
    publication. An arbitrary later interleaving must first traverse
    the same six steps, with no alternative early branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open Offset.Alone (Only)
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
variable {p : Schema.Program} {rest : Mutex.Machine} {n minimum slice : Nat}
    {pick : Profiles.Policy} {b : Raw.Budget} {s z : SharedHeap.State}
    {cs : List Sweep.Change} {v : Mutex.Start}

def BalanceAt (m : Mutex.Machine) (o : Heap.Oracle) (q : Mutex.Start) (r : Mutex.Table) :=
  let start := fresh (r.tasks.next-2)
  ∃ s, Sweep.Track m policy o 10 q start (.running r) s ∧
    SharedHeap.Kept start s ∧ Payload.Holds policy.view policy.read s r ∧
    ∀ order, order.Perm s.roots → ∃ u, Sweep.run s order = some u ∧
      Sweep.Closed s u ∧ SharedHeap.Balance s u
        (Payload.Inventory.inspect policy.view policy.read r) []

theorem afterSetup (h : RecordedAt m o q t) : BalanceAt m o q t := by
  obtain ⟨run,kept,holds,_,_,_,done⟩ := h
  exact ⟨_,run,kept,holds,done⟩

theorem Segment.route (series : Segment m o n r s u) (size : r.tasks.next = 2)
    (atStart : Sweep.Track m policy o 10 q (fresh 0) (.running r) s)
    (path : Tasks.Reachable m (.running r) (.running t)) :
    BalanceAt m o q t ∨ Tasks.Reachable m (.running u) (.running t) := by
  induction series with
  | done => exact .inr path
  | move held step effect _ ih =>
    rcases Coverage.Transcript.Startup.front path with eq|⟨x,go,rest⟩
    · cases eq
      left
      have kept := Sweep.conserved (valid _) atStart
      have seen := (Payload.Inventory.aligned kept.1).mp held
      unfold BalanceAt
      rw [size]
      exact ⟨_,atStart,kept,seen,fun _ order => Sweep.drain seen order⟩
    have eq := step.2.1 _ go
    subst x
    exact ih (step.2.2.2.trans size) (.next atStart go effect) rest

def starting (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat) (q : Mutex.Start) := do
  let (r,cs) ← seed p root.budget (installed p pick minimum slice) 6 (Mutex.initial q) (fresh 0)
  guard (shape cs && scan r)
  return r

theorem openedSeed (hit : starting p pick minimum slice q = some r) (both : Both o) :
    let m := system p pick minimum slice o
    setup m q = some r ∧ Segment m o 6 (Mutex.initial q) (fresh 0) r ∧
      r.tasks.next = 2 ∧ ∃ v, Only r v := by
  simp only [starting,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Static.guarded,Bool.and_eq_true] at hit
  obtain ⟨r,_,run,_,⟨shape,valid⟩,rfl⟩ := hit
  obtain ⟨trace,series,size,one⟩ := forcedSteps both (show Only (Mutex.initial q) q from Offset.Alone.alone q) run
  refine ⟨?_,series,size,one⟩
  change r.tasks.next = 2 at size
  rw [setup,system,trace]
  simp [size,shape,valid,guard]

theorem initialFrames (hit : starting p pick minimum slice q = some r) :
    Frames r ∧ r.tasks.next = 2 ∧ ∃ v, Only r v := by
  have ok : Both grant := ⟨rfl,rfl⟩
  obtain ⟨start,_,last⟩ := openedSeed hit ok
  exact ⟨(opened start ok).2.1,last⟩

theorem complete (hit : starting p pick minimum slice q = some r) (both : Both o)
    (law : Stable (system p pick minimum slice o) r) :
    let m := system p pick minimum slice o
    ∀ t, Tasks.Reachable m (Tasks.initial 10 q) (.running t) → BalanceAt m o q t := by
  obtain ⟨start,series,_⟩ := openedSeed hit both
  intro m t path
  rcases series.route (q := q) rfl .start path with early | late
  · exact early
  exact afterSetup (every start both law t late)

#print axioms afterSetup
#print axioms Segment.route
#print axioms openedSeed
#print axioms initialFrames
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
