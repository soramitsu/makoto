import HostWorkerSignalRoster

/-! Lift the task accounts through a cooperative transition. Each
    ordinary worker step retains its prior bound. A notifying worker
    pays for eight source ticks and leaves its own slot done. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener
variable {base : Mutex.Machine} {i tag minimum slice : Nat} {yes : Bool}
    {a : HostBox.Request emptyObs} {act : Mutex.Act} {budget : Raw.Budget}

variable {s t : Joint} {now : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster mutation freshPool)
open Duration (Meter ListenerRules Issues countLimit)
variable {xs : List Nat} {r u : Table} {v : Start} {driver : Mutex.Machine}
    {k : Choice} {ks : List Choice}

theorem terminal (h : Paid p b r xs) (law : ListenerRules p b base)
    (live : r.tasks.read i = some (.live 14 w)) (ne : i ≠ 1)
    (worker : w.ctrl.live.fid = 7) (cost : w.ctrl.ticks + 8 ≤ b.steps) :
    Paid p b (done r i) (xs ++ [i]) ∧ (done r i).tasks.next ≤ r.tasks.next + [i].count 1 := by
  apply charge (driver := retiring p b base) (act := .ret Raw.Full.unit)
    h live ⟨trivial,trivial⟩ (.finish ne) _ (fun _ => rfl)
  intro low
  have before := h.issued i low (h.rows.active live).2.1
  rcases before with ⟨_,_,_,seen,fresh⟩ | ⟨_,account,_⟩
  · cases Option.some.inj (seen.symm.trans live)
    have fid := (fresh.initial law.entry).1
    rw [worker] at fid
    contradiction
  obtain ⟨prior,(⟨_,seen,lower,_⟩|⟨gone,_⟩)⟩ := account
  · cases Option.some.inj (seen.symm.trans live)
    refine .inr ⟨Nat.zero_lt_succ _,⟨prior,.inr ⟨.inr ?_,by omega⟩⟩,?_⟩
    · simp [Tasks.Table.put]
    intro u hit
    simp [Tasks.Table.put] at hit
  rw [live] at gone
  rcases gone with hit|hit <;> cases hit

theorem Event.paid (ev : Event p b budget base s k t) (law : ListenerRules p b base)
    (h : Paid p b s.pool xs) :
    Paid p b t.pool (xs ++ [slot k]) ∧
      t.pool.tasks.next ≤ s.pool.tasks.next + [slot k].count 1 := by
  cases ev with
  | @select _ i tag q grant same live free fire =>
    have active := h.rows.active live
    refine charge h live (law.birth q) fire ?_ ?_
    · intro worker
      exact (h.issued i worker active.2.1).advance law live fire
    intro ne
    obtain ⟨low,high,_,tagged⟩ := active
    cases tagged ne
    have localOp := (h.issued i (by omega) high).localTurn law live
    exact (Constructor.Entry.Dispatch.Rules.Levels.Rounds.workerFrame localOp fire).1
  | signal notice =>
    obtain ⟨q,c,m,z,live,sent,last,ticks⟩ := notice.issued
    rw [notice.after]
    exact terminal h law live notice.worker sent.worker (ticks ▸ last.paid)
  | park _ slept =>
    cases slept with
    | blocked => exact ⟨idle h,Nat.le_add_right _ _⟩
    | cancelled live _ _ => exact ⟨primary base h live _,Nat.le_add_right _ _⟩
    | early live _ _ _ => exact ⟨primary base h live _,Nat.le_add_right _ _⟩
  | wake live _ _ => exact ⟨primary base h live _,Nat.le_add_right _ _⟩


#print axioms terminal
#print axioms Event.paid
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
