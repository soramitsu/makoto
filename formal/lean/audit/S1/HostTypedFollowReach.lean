import HostTypedFollowRow

/-! Induct over every finite task schedule. The safety consequence of
    the package excludes an invalid dispatch at any live slot. There
    is no assumption about which task runs next or eventual progress. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

def Rows (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) : PoolState emptyObs → Prop
  | .running r => ∀ i, i ≠ 1 → Row p b m (r.tasks.read i)
  | _ => True

theorem other {act : Mutex.Act} (rules : Rules p worker m) (available : Available m t)
    (held : Row p worker m (r.tasks.read j))
    (issue : Duration.Issues p q act) (away : j ≠ i)
    (fire : Tasks.Fire m r i tag act (.running t)) : Row p worker m (t.tasks.read j) := by
  cases fire with
  | @spawnYes ty child k =>
    obtain ⟨fresh,tag',born⟩ := issue
    subst ty
    by_cases newSlot : j = r.tasks.next
    · subst j
      exact start rules available fresh ⟨born.2.2.1,born.2.2.2.1⟩
        (by simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put])
    simpa only [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,if_neg newSlot,
      if_neg away] using held
  | join => exact issue.2.elim
  | _ => simpa only [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,if_neg away] using held

theorem selected (rules : Rules p worker m) (available : Available m t)
    (rows : Rows p worker m (.running r)) (live : r.tasks.read i = some (.live tag q))
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) : Rows p worker m (.running t) := by
  intro j workerId
  by_cases chosen : j = i
  · subst j
    have old := rows i workerId
    rw [live] at old
    obtain ⟨rfl,actor⟩ := old
    exact resumed rules available (advanced rules actor fire)
  exact other rules available (rows j workerId) (rules.issue q) chosen fire

variable {x : PoolState emptyObs}

theorem all (rules : Rules p worker m)
    (safe : ¬ Tasks.Reachable m (Tasks.initial 10 q) (.fault .invalid))
    (path : Tasks.Reachable m (Tasks.initial 10 q) x) : Rows p worker m x := by
  induction path with
  | refl =>
    intro j away
    simp [Tasks.Table.empty,Tasks.Table.push,Tasks.Table.put,away,Row]
  | @step u z prior step ih =>
    cases step with
    | schedule live fire =>
      cases z with
      | running t =>
        apply selected rules _ ih live fire
        intro j tag w slot bad
        exact safe (.step (.step prior (.schedule live fire))
          (.schedule slot (by rw [bad]; exact .fault)))
      | fault | exit => trivial

#print axioms other
#print axioms selected
#print axioms all
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
