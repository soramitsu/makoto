import HostCellFiniteMeetingFinish

/-! Move the park back through any finite sequence of continuing
    worker actions. A blocked caller cannot repeat the park. The worker
    advances the real task table without altering the caller's status. -/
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

open Joined (Path Finishes)
variable {d : Table} {n : Nat}

structure Advances (p : Schema.Program) (f : Func) (u : Start) (r t : Table) : Prop where
  active : ∃ q, r.tasks.read 2 = some (.live 14 q)
  continues : ∃ q, t.tasks.read 2 = some (.live 14 q)
  select : Tasks.Selection.select (full p f) (present r u) 2 {} = some (present t u)
  step : Tasks.Step (full p f) (.running (present r u)) (.running (present t u))

theorem unchanged (act : Advances p f u r t) :
    worker p f outs ⟨present r u,m,phase⟩ = some ⟨present t u,m,phase⟩ := by
  obtain ⟨q,here⟩ := act.active
  obtain ⟨v,there⟩ := act.continues
  have first : (present r u).tasks.read 2 = some (.live 14 q) := here
  have last : (present t u).tasks.read 2 = some (.live 14 v) := there
  simp only [worker,first,act.select,last,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def Bound (p : Schema.Program) (f : Func) (b : Raw.Budget) (now : Nat)
    (outs : Cooperative.Codes Raw.Full.Value) (u : Start) (goal : Snapshot)
    (n : Nat) (r : Table) : Prop :=
  let step := Step p f b now outs
  Finishes step goal n (asleep p b r u) ∧ Finishes step goal (n+1) (start r u)

theorem earlier {goal : Snapshot} (act : Advances p f u r t)
    (site : Park.park p b u = some (saved p b u))
    (wake : Park.Delivery p b u w now cancel timeout)
    (endAt : Bound p f b now (codes cancel timeout) u goal n t) :
    Bound p f b now (codes cancel timeout) u goal (n+1) r := by
  let step := Step p f b now (codes cancel timeout)
  have workerOnly : Finishes step goal (n+1) (asleep p b r u) := by
    refine .move ⟨asleep p b t u,.worker,unchanged act⟩ ?_
    rintro y ⟨i,h⟩
    cases i with
    | parent => rw [turn,waitOnly] at h; contradiction
    | worker =>
      rw [turn,asleep,unchanged act] at h
      cases h
      exact endAt.1
  refine ⟨workerOnly,.move ⟨start t u,.worker,unchanged act⟩ ?_⟩
  rintro y ⟨i,h⟩
  cases i with
  | parent =>
    rw [turn,pause site wake] at h
    cases h
    exact workerOnly
  | worker =>
    rw [turn,start,unchanged act] at h
    cases h
    exact endAt.2

theorem overlap (path : Path (Advances p f u) d n r) (job : Park.Worker p f s g w r)
    (site : Park.park p b u = some (saved p b u))
    (wake : Park.Delivery p b u w now cancel timeout) :
    Bound p f b now (codes cancel timeout) u (result p b r u) (2+n) d := by
  have all := (converges job site wake).1
  have early : Step p f b now (codes cancel timeout) (start r u) (asleep p b r u) :=
    ⟨.parent,pause site wake⟩
  have lift {k : Nat} {t : Table} (moves : Path (Advances p f u) d k t)
      (l : Nat) (target : Snapshot)
      (done : Bound p f b now (codes cancel timeout) u target l t) :
      Bound p f b now (codes cancel timeout) u target (l+k) d := by
    induction moves generalizing l with
    | here => exact done
    | @more j _ _ _ go ih =>
      rw [show l + (j + 1) = (l+1) + j by omega]
      exact ih _ (earlier go site wake done)
  exact lift path 2 _ ⟨(Joined.shorten all early).2,all⟩

#print axioms unchanged
#print axioms earlier
#print axioms overlap

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
