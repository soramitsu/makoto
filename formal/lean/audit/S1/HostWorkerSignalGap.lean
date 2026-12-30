import HostWorkerSignalMeter

/-! Bound every interval without a main selection, counting worker
    notifications as worker steps. Subtract the worker selections
    already charged before this interval. The estimate applies to
    completed steps only. It cannot force the scheduler to wake a task. -/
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

theorem Trace.paid (run : Trace p b budget base s ks t) (law : ListenerRules p b base)
    (h : Paid p b s.pool xs) :
    Paid p b t.pool (xs ++ ks.map slot) ∧
      t.pool.tasks.next ≤ s.pool.tasks.next + (ks.map slot).count 1 := by
  induction run generalizing xs with
  | done => simpa using h
  | @move s u t k ks _ first _ ih =>
    obtain ⟨before,cursor⟩ := first.paid law h
    obtain ⟨after,more⟩ := ih before
    refine ⟨by simpa [List.append_assoc] using after,?_⟩
    have sum : ((k::ks).map slot).count 1 = [slot k].count 1 + (ks.map slot).count 1 := by
      change ([slot k] ++ ks.map slot).count 1 = _
      rw [List.count_append]
    rw [sum]
    omega

theorem Paid.total (h : Paid p b r xs) :
    xs.length ≤ xs.count 1 + (r.tasks.next-2)*b.steps := by
  have low := h.rows.cursor
  exact countLimit (r.tasks.next-2) b.steps xs h.zero (fun i hi => h.future i (by omega))
    (fun i pos hi => (h.issued i pos (by omega)).limit)

theorem Trace.gap (run : Trace p b budget base s ks t) (law : ListenerRules p b base)
    (h : Paid p b s.pool xs) (only : (ks.map slot).count 1 = 0) :
    ks.length + (xs.length - xs.count 1) ≤ (s.pool.tasks.next-2)*b.steps := by
  obtain ⟨endAt,cursor⟩ := run.paid law h
  have size := endAt.total
  rw [only,Nat.add_zero] at cursor
  have cap := Nat.mul_le_mul_right b.steps (Nat.sub_le_sub_right cursor 2)
  simp only [List.length_append,List.length_map,List.count_append,only] at size
  have low := List.count_le_length (a := 1) (l := xs)
  omega

variable {ls : List Choice}

theorem Trace.between (prefixRun : Trace p b budget base (fresh w) ls s)
    (run : Trace p b budget base s ks t) (law : ListenerRules p b base)
    (only : (ks.map slot).count 1 = 0) :
    ks.length + (ls.length - (ls.map slot).count 1) ≤ (s.pool.tasks.next-2)*b.steps := by
  have before := (prefixRun.paid law (initial p b w)).1
  simpa using run.gap law before only

theorem Trace.mainTurn (prefixRun : Trace p b budget base (fresh w) ls s)
    (run : Trace p b budget base s ks t) (law : ListenerRules p b base)
    (long : (s.pool.tasks.next-2)*b.steps < ks.length) :
    1 ∈ ks.map slot := by
  apply Classical.byContradiction
  intro miss
  have paid := prefixRun.between run law (List.count_eq_zero_of_not_mem miss)
  omega

theorem Trace.total (run : Trace p b budget base (fresh w) ks t)
    (law : ListenerRules p b base) :
    ks.length ≤ (ks.map slot).count 1 * (b.steps+1) := by
  obtain ⟨h,grow⟩ := run.paid law (initial p b w)
  change t.pool.tasks.next ≤ 2 + (ks.map slot).count 1 at grow
  have cap := Nat.mul_le_mul_right b.steps
    (show t.pool.tasks.next - 2 ≤ (ks.map slot).count 1 by omega)
  have size := h.total
  simp only [List.nil_append,List.length_map] at size
  rw [Nat.mul_succ]
  omega


#print axioms Trace.paid
#print axioms Paid.total
#print axioms Trace.gap
#print axioms Trace.between
#print axioms Trace.mainTurn
#print axioms Trace.total
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
