import HostWorkerSignalGap

/-! Recover the worker bound from the same bytes and settings used
    by the joint replay. If the listener is parked and no notification
    occurs, any successful continuation spends only worker turns. -/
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

variable {bs : List UInt8} {ls : List Choice}

theorem rules (ok : check bs a minimum slice b budget ks = some (p,w,s)) :
    ListenerRules p b (Configured.activeAt p a minimum slice b) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,r,init,_,_,rfl,rfl,rfl⟩ := ok
  simp only [Configured.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at init
  obtain ⟨v,_,_,⟨⟨_,code⟩,entry⟩,rest⟩ := init
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨_,_,rfl,_,_⟩ := rest
  exact Configured.combinedRules code entry

theorem Trace.dormant (run : Trace p b budget base s ks t)
    (sleeping : s.main.wait = .park none) (silent : ks.all quiet = true) :
    (ks.map slot).count 1 = 0 := by
  induction run with
  | done => rfl
  | @move s u t k ks used first _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at silent
    obtain ⟨no,rest⟩ := silent
    rcases stopped sleeping used with ⟨i,grant,rfl,ne⟩|⟨i,rfl⟩
    · cases first with
      | select same _ _ _ =>
        have tail := ih (same ▸ sleeping) rest
        simp [slot,ne,tail]
    contradiction

theorem limits (ok : check bs a minimum slice b budget ks = some (p,w,s)) :
    ks.length ≤ (ks.map slot).count 1 * (b.steps+1) ∧
    Paid p b s.pool (ks.map slot) := by
  have log := (fromCore ok).2.2.2
  have law := rules ok
  exact ⟨log.total law,by simpa using (log.paid law (initial p b w)).1⟩

theorem interval (ok : check bs a minimum slice b budget ks = some (p,w,s))
    (ran : play p b budget (Configured.activeAt p a minimum slice b) s ls = some t)
    (only : (ls.map slot).count 1 = 0) :
    ls.length + (ks.length - (ks.map slot).count 1) ≤ (s.pool.tasks.next-2)*b.steps :=
  (fromCore ok).2.2.2.between (played boundOrigin ran) (rules ok) only

theorem parked (ok : check bs a minimum slice b budget ks = some (p,w,s))
    (ran : play p b budget (Configured.activeAt p a minimum slice b) s ls = some t)
    (sleeping : s.main.wait = .park none) (silent : ls.all quiet = true) :
    ls.length + (ks.length - (ks.map slot).count 1) ≤ (s.pool.tasks.next-2)*b.steps ∧
    t.main = s.main ∧ t.pool.tasks.read 1 = s.pool.tasks.read 1 := by
  have trail := played boundOrigin ran
  have rows := (limits ok).2.rows
  obtain ⟨q,live⟩ := rows.parent
  obtain ⟨hold,_,still⟩ := trail.waiting sleeping silent rows.cursor live
  exact ⟨interval ok ran (trail.dormant sleeping silent),hold,still.trans live.symm⟩


#print axioms rules
#print axioms Trace.dormant
#print axioms limits
#print axioms interval
#print axioms parked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
