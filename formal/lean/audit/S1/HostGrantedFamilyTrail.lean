import HostGrantedFamilySeed

/-! Lift real grant executions from handoff, including the original
    allocation and option moves. Only the task watermark at the end
    is needed for the size of the projected heap. No dispatch bound
    occurs in the invariant or the theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

def setup (m : Mutex.Machine) (q : Mutex.Start) := do
  let (r,cs) ← preload m (Mutex.initial q) (List.replicate 6 (1,false))
  guard (shape cs && r.tasks.next == 2 && scan r)
  return r

def RecordedAt (m : Mutex.Machine) (o : Heap.Oracle) (q : Mutex.Start) (r : Mutex.Table) :=
  let allowance := r.tasks.next - 2
  let state := ledger allowance (workers r)
  Sweep.Track m policy o 10 q (fresh allowance) (.running r) state ∧
    SharedHeap.Kept (fresh allowance) state ∧
    Payload.Holds policy.view policy.read state r ∧
    state.data.next = 2 ∧ state.data.store.retired = [] ∧ state.data.stock = [] ∧
    ∀ order, order.Perm state.roots → ∃ u, Sweep.run state order = some u ∧
      Sweep.Closed state u ∧ SharedHeap.Balance state u
        (Payload.Inventory.inspect policy.view policy.read r) []

theorem opened (start : setup m q = some r) (both : Both o) :
    Recorded r ∧ Frames r ∧ r.tasks.next = 2 ∧
    ∀ n, Sweep.Track m policy o 10 q (fresh n) (.running r) (ledger n []) := by
  simp only [setup,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at start
  obtain ⟨r,_,run,_,⟨⟨matchOps,size⟩,scan⟩,rfl⟩ := start
  cases recognized matchOps
  have all (n : Nat) : Sweep.Track m policy o 10 q (fresh n) (.running r) (ledger n []) :=
    reached run .start (install n both)
  have finite : Recorded r := Tasks.Selection.Terminal.Search.bounded
    (m := m) (t := 10) (q := q) (out := .running r) (Sweep.project (all 0))
  exact ⟨finite,checked finite scan,size,all⟩

theorem covered (start : setup m q = some r) (both : Both o) (path : Path m r t) :
    RecordedAt m o q t := by
  obtain ⟨_,_,size,each⟩ := opened start both
  obtain ⟨lifted,_,owned,_⟩ := account path size (by omega : t.tasks.next ≤ t.tasks.next-2+2) o
  have trace := tracked lifted (each _)
  exact ⟨trace,Sweep.conserved (valid _) trace,owned,rfl,rfl,rfl,fun _ perm => Sweep.drain owned perm⟩

theorem every (start : setup m q = some r) (both : Both o) (law : Stable m r) :
    ∀ t, Tasks.Reachable m (.running r) (.running t) → RecordedAt m o q t :=
  fun _ path => covered start both (ready (opened start both).1 law path)

def run (m : Mutex.Machine) (q : Mutex.Start) (ds : Choices) := do
  let r ← setup m q
  play m r ds

theorem interpreted {ds : Choices} (ok : run m q ds = some t) (both : Both o) :
    Tasks.Reachable m (Tasks.initial 10 q) (.running t) ∧ RecordedAt m o q t := by
  obtain ⟨_,start,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨finite,active,_⟩ := opened start both
  have actual := covered start both (continued finite (.start active) done)
  exact ⟨Sweep.project actual.1,actual⟩

#print axioms opened
#print axioms covered
#print axioms every
#print axioms interpreted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
