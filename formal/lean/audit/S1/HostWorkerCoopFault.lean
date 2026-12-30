import HostWorkerCoopSource

/-! Classify each old task fault even in a state where another
    task needs a reserve. A lock callback failure or an unrelated
    dispatch fault cannot pass this check by being unscheduled. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

variable {why : Raw.Full.Fault}

def ExplainedAt (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (i : Nat) (w : Start) (why : Raw.Full.Fault) (fee : Nat) :=
  (i = 1 ∧ (Pending p d s ∨ Pending p high s)) ∨
  (i ≠ 1 ∧ why = .invalid ∧
    ((∃ t, notify p b m s i = some t ∧ Signalled p b m s i t) ∨
      ∃ k, b.steps < k ∧ k+1 ≤ fee ∧ WorkerCost p b m s i w k))

theorem notifyFault (live : s.pool.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why))
    (hit : notify p b m s i = some u) : why = .invalid := by
  obtain ⟨_,_,_,_,slot,_⟩ := (signalled hit).issued
  cases live.symm.trans slot
  simp only [notify,live,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i declined
  rw [declined] at fire
  cases fire
  rfl

theorem Reviewed.fault (checked : Reviewed p b d high m s fee) (origin : Origins p b m)
    (live : s.pool.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why)) :
    ExplainedAt p b d high m s i w why fee := by
  rcases checked i tag w live with now|⟨cost,le,cause⟩
  · simp only [answered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      Option.isSome_iff_exists,List.all_eq_true] at now
    rcases now with ((wait|⟨rfl,attempt⟩)|⟨t,hit⟩)|all
    · obtain ⟨rfl,_⟩ := dormant (p := p) (b := b) (m := m) (d := d) wait
      exact .inl ⟨rfl,.inl (.inl wait)⟩
    · have act : listen p d m s = true := by
        simpa only [listen,Bool.or_eq_true,Option.isSome_iff_exists] using attempt
      rcases listenerCost act with pending|done
      · exact .inl ⟨rfl,.inl pending⟩
      exact (returnClean live done fire).elim
    · exact .inr ⟨(signalled hit).worker,notifyFault live fire hit,.inl ⟨t,hit,signalled hit⟩⟩
    have mem : false ∈ Segments.grants (m.dispatch w) := by
      cases m.dispatch w <;> simp [Segments.grants]
    obtain ⟨_,hit⟩ := all false mem
    exact (ordinaryClean origin live fire hit).elim
  rcases cause with ⟨rfl,_,_,pending|done⟩|⟨other,short,need⟩
  · exact .inl ⟨rfl,.inr pending⟩
  · exact (returnClean live done fire).elim
  refine .inr ⟨other,?_,.inr ⟨cost,short,le,need⟩⟩
  rcases need with ⟨_,_,slot,_,_,denied,_⟩ | ⟨_,_,hit,_⟩
  · cases live.symm.trans slot
    rw [denied] at fire
    cases fire
    rfl
  exact notifyFault live fire hit

#print axioms notifyFault
#print axioms Reviewed.fault
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
