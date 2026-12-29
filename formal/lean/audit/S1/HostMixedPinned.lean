import HostMixedReadback

/-! After launch, a fixed allocation cursor in the reference run
    suffices for all caller ceilings. It is enough to exclude one
    kind of local action. No restriction on the order of task
    selections or on the values returned from locks is required. -/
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

def Pinned (m : Mutex.Machine) (t : Mutex.Table) (k : Nat) : Prop :=
  ∀ r, Tasks.Reachable m (.running t) (.running r) →
    ∀ i tag q, r.tasks.read i = some (.live tag q) → q.data.next = k

def Stable (m : Mutex.Machine) (t : Mutex.Table) : Prop :=
  ∀ r, Tasks.Reachable m (.running t) (.running r) →
    ∀ i tag q, r.tasks.read i = some (.live tag q) →
      ∀ v, m.dispatch q = .next v → v.data.next ≠ q.data.next + 1

def Quiet (p : Schema.Program) (a : HostBox.Request emptyObs)
    (m : Mutex.Machine) (t : Mutex.Table) : Prop :=
  ∀ r, Tasks.Reachable m (.running t) (.running r) →
    ∀ i tag q, r.tasks.read i = some (.live tag q) → queryAt p a q = none

theorem Pinned.stable (h : Pinned m t k) : Stable m t := by
  intro r path i tag q live v moved
  have step : Tasks.Step m (.running r) (.running (r.resume i tag v)) := by
    apply Tasks.Step.schedule live
    rw [moved]
    exact .next
  have now := h r path i tag q live
  have later := h _ (path.step step) i tag v (by simp [Tasks.Pool.resume,Tasks.Table.put])
  omega

theorem Stable.quiet (pos : 0 < slice)
    (clean : Stable (Clock.renew p a minimum slice worker) t) :
    Quiet p a (Clock.renew p a minimum slice worker) t := by
  intro r path i tag q live
  cases hit : queryAt p a q with
  | none => rfl
  | some w =>
    obtain ⟨v,act,rise⟩ := price pos hit minimum worker
    exact False.elim (clean r path i tag q live v act rise)

theorem Quiet.noQuery (h : Quiet p a m t) (path : Tasks.Reachable m (.running t) (.running r))
    (live : r.tasks.read i = some (.live j q)) (n : Nat) (w : Wrap) :
    wrapper p (recap a n).budget q ≠ some w := by
  intro hit
  have present := queried hit
  rw [h r path i j q live] at present
  contradiction

theorem againstFlip (pos : 0 < slice) :
    let m := Clock.renew p a minimum slice worker
    Quiet p a m t ↔
      ∀ r, Tasks.Reachable m (.running t) (.running r) → ∀ i tag q,
        r.tasks.read i = some (.live tag q) →
          (machine p (recap a (q.ctrl.ticks+1)).budget (fun i => !a.oracle i) m).dispatch q =
            m.dispatch q := by
  dsimp only
  constructor
  · intro silent r path i tag q live
    have agree : Agree p (recap a (q.ctrl.ticks+1)).budget a.oracle (fun j => !a.oracle j) q :=
      fun w hit => False.elim (silent.noQuery path live _ w hit)
    exact (consistent agree _).trans (Clock.activeDispatch pos _ minimum p a worker q)
  intro same r path i tag q live
  cases hit : queryAt p a q with
  | none => rfl
  | some w =>
    have use : wrapper p (recap a (q.ctrl.ticks+1)).budget q = some w := hit
    exact False.elim (changed use (Clock.renew p a minimum slice worker) a.oracle
      ((same _ path i tag q live).trans (Clock.activeDispatch pos _ minimum p a worker q).symm))

#print axioms Pinned.stable
#print axioms Stable.quiet
#print axioms Quiet.noQuery
#print axioms againstFlip
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
