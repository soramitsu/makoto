import HostCellRelayExploration

/-! A retry after an accept error may take the success edge or
    the next error edge. Check the actual cursor. Exhaustion must
    follow from the interpreter, including the original prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

variable {b : Raw.Budget} {c t : Raw.Config Raw.Window} {k : Nat}
    {m v : HostBox.Memory emptyObs}

theorem exhausted (path : Live Raw.machine (generic o) p f b n c m t v)
    (time : spent Raw.machine b t = true) :
    drive Raw.machine (generic o) p f b (n + (k+1)) c m =
      .rejected .limit (place Raw.machine t.live.stack) (t.ticks+1) := by
  induction path with
  | here =>
    rw [Nat.zero_add,drive]
    simp only [time,if_true]
    rfl
  | @more n c t m v d go _ ih =>
    rw [Nat.succ_add,drive]
    simp only [Raw.Full.unspent (.inl go.2.2.1),Bool.false_eq_true,ite_false,
      go.1,go.2.1,go.2.2.1,go.2.2.2,ite_true,ih time]
    rfl

def cutoff (p : Schema.Program) (u : Start) (second : Int) : Bool :=
  let site := if 0 < second then 46 else 32
  place Raw.machine u.ctrl.live.stack == site && u.ctrl.ticks == 64 &&
    spent Raw.machine root.budget u.ctrl &&
    match (Raw.step Raw.machine p root.budget {} u.ctrl).status with
    | .abort .steps => true
    | _ => false

structure Retry (p : Schema.Program) (f : Func) (q u : Start) (xs : List Nat)
    (second : Int) : Prop where
  cursor : place Raw.machine u.ctrl.live.stack = (if 0 < second then 46 else 32)
  ticks : u.ctrl.ticks = 64
  raw : (Raw.step Raw.machine p root.budget {} u.ctrl).status = .abort .steps
  full : ∀ o n, drive Raw.machine (generic o) p f root.budget (xs.length + (n+1))
    q.ctrl q.data = .rejected .limit (if 0 < second then 46 else 32) 65

theorem retried {second : Int} (ran : ∀ o, Route p f o xs q u)
    (stop : cutoff p u second) : Retry p f q u xs second := by
  simp only [cutoff,Bool.and_eq_true,beq_iff_eq] at stop
  obtain ⟨⟨⟨site,atEnd⟩,spent⟩,raw⟩ := stop
  refine ⟨site,atEnd,?_,?_⟩
  · split at raw <;> first | assumption | contradiction
  intro o n
  rw [exhausted (ran o).result.1 spent,site,atEnd]

#print axioms exhausted
#print axioms retried
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
