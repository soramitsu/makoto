import HostTaskClockConvert
import HostCellRelayCommute

/-! Select a real worker in the first free slot. The two immediate
    actions commute. Both orders give the identical pool, retaining
    the converted parent, service entry and both registry cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
open Mutex.Accept.Choices (Solo Forced)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {n : Nat} {x : Delivery} {y : PoolState emptyObs}

def Setup.before (s : Setup) := s.table.resume 1 10 s.launch
def Delivery.fork (x : Delivery) (s : Setup) := resultPool s.before x.issued x.child true
def Delivery.both (x : Delivery) (s : Setup) :=
  ((x.fork s).resume 1 10 x.parent).resume 2 14 x.service

theorem Setup.alone (s : Setup) : Solo s.before s.launch := by
  have first : Solo (installed (pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle) s.middle :=
    (Rounds.soloFirst s.initial).resume s.middle
  have next : Solo s.table s.parent := first.resume s.parent
  exact next.resume s.launch

theorem Delivery.pair (x : Delivery) (s : Setup) : Choices.Pair (x.fork s) x.reply x.child :=
  s.alone.fork rfl x.issued x.child

theorem Prepared.forked (h : Prepared bs p a s worker x) (paid : 62 ≤ n) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial (recap a n).fid s.initial) (.running (x.fork s)) := by
  have start := (h.ready.launched (n := n) (by omega) worker).1
  have offer := h.offerAt n
  rw [if_pos paid] at offer
  exact start.step ((Choices.forkStep (s.alone.row offer)).mpr (.inr rfl))

theorem Prepared.cutoff (h : Prepared bs p a s worker x) (room : 28 < n) (short : n < 64) :
    FailedRun bs p (recap a n) (checkedTail p (recap a n) worker) .limit := by
  by_cases enough : 57 ≤ n
  · by_cases launched : 62 ≤ n
    · have stop := h.convertAt n
      rw [if_neg (by omega)] at stop
      exact failedAction (h.ready.opened room) (h.forked launched) (x.pair s).parent stop
    have stop := h.offerAt n
    rw [if_neg launched] at stop
    exact failedAction (h.ready.opened room) (h.ready.launched enough worker).1 s.alone.1 stop
  exact h.ready.failed room (by omega) worker

theorem Prepared.firstMoves (h : Prepared bs p a s worker x) (paid : 64 ≤ n) :
    Tasks.Step (checkedMachine p (recap a n) worker) (.running (x.fork s)) y ↔
      y = .running ((x.fork s).resume 1 10 x.parent) ∨
      y = .running ((x.fork s).resume 2 14 x.service) := by
  have left := h.convertAt n
  rw [if_pos paid] at left
  exact Choices.firstSteps ((x.pair s).row left (h.workerStep n).1)

theorem Prepared.joined (h : Prepared bs p a s worker x) (paid : 64 ≤ n)
    (move : Tasks.Step (checkedMachine p (recap a n) worker) (.running (x.fork s)) y) :
    Tasks.Step (checkedMachine p (recap a n) worker) y (.running (x.both s)) := by
  rcases (h.firstMoves paid).mp move with rfl|rfl
  · apply Tasks.Step.schedule ((x.pair s).left x.parent).worker
    rw [(h.workerStep n).1]
    exact .next
  have left := h.convertAt n
  rw [if_pos paid] at left
  apply Tasks.Step.schedule ((x.pair s).right x.service).parent
  rw [left,Delivery.both,Relay.Schedule.exchange]
  exact .next

theorem Prepared.running (h : Prepared bs p a s worker x) (paid : 64 ≤ n) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial (recap a n).fid s.initial) (.running (x.both s)) ∧
    Choices.Pair (x.both s) x.parent x.service ∧
    (x.both s).cells = s.table.cells ∧
    Passage p (recap a n).budget x.reply.ctrl x.parent.ctrl ∧
    Passage p worker x.child.ctrl x.service.ctrl := by
  have first := (h.firstMoves paid).mpr (.inl rfl)
  exact ⟨((h.forked (n := n) (by omega)).step first).step (h.joined paid first),
    ((x.pair s).left x.parent).right x.service,rfl,h.parentPassage paid,(h.workerStep n).2⟩

#print axioms Setup.alone
#print axioms Delivery.pair
#print axioms Prepared.forked
#print axioms Prepared.cutoff
#print axioms Prepared.firstMoves
#print axioms Prepared.joined
#print axioms Prepared.running
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
