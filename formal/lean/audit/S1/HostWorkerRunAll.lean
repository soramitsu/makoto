import HostWorkerConfigured

/-! Replay choices through the actual retry machine and derive the
    exact per-slot count from the ordered log. No worker number or
    per-turn site filter is an input to this check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (CellOps Log Roster)
variable {a : HostBox.Request emptyObs} {minimum slice k : Nat} {o : Heap.Oracle}
    {xs : List (Nat × Bool)} {ys : Events} {bs : List UInt8} {s : Clock.Setup}

def schedule (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :
    List (Nat × Bool) → Table → Option Table
  | [],r => some r
  | (j,yes)::ds,r => do
    let some (.live tag q) := r.tasks.read j | none
    let u ← choose p b m r j tag q yes
    schedule p b m ds u

theorem scheduledLog (ops : CellOps p b m) (ran : schedule p b m xs t = some u)
    (prior : Log m r ys t) :
    ∃ events, Log m r (ys ++ events) u ∧ events.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing t ys with
  | nil =>
    cases ran
    exact ⟨[],by simpa using prior,rfl⟩
  | cons move rest ih =>
    obtain ⟨j,yes⟩ := move
    rw [schedule] at ran
    split at ran <;> try contradiction
    rename_i g w live
    obtain ⟨v,paid,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨es,path,same⟩ := ih more (.record prior live (chosen ops live paid))
    exact ⟨(j,m.dispatch w)::es,by simpa [List.append_assoc] using path,by simp [same]⟩

def checkedRun (bs : List UInt8) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) (k : Nat) (o : Heap.Oracle) (xs : List (Nat × Bool)) :
    Option (Schema.Program × Clock.Setup × Table) := do
  let (p,s) ← Clock.setup bs a
  guard (layout p && clearEntry p)
  let t ← schedule p worker (service p a minimum slice worker k o) xs s.before
  return (p,s,t)

theorem checkedTrace (ok : checkedRun bs a minimum slice b k o xs = some (p,s,t)) :
    Clock.Ready bs p a s ∧ ∃ es, Log (service p a minimum slice b k o) s.before es t ∧
      es.map Prod.fst = xs.map Prod.fst ∧ Tracked p b 2 es t := by
  simp only [checkedRun,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,s,setup,_,⟨code,entry⟩,t,ran,rfl,rfl,rfl⟩ := ok
  obtain ⟨es,path,same⟩ := scheduledLog (cells p a minimum slice b k o) ran .start
  exact ⟨Clock.ready setup,es,path,same,beforeLaunch code entry path⟩

theorem checkedCounts (ok : checkedRun bs a minimum slice b k o xs = some (p,s,t))
    (low : 2 ≤ i) (high : i < t.tasks.next) : Meter p b i ((xs.map Prod.fst).count i) t := by
  obtain ⟨_,es,_,same,tracked⟩ := checkedTrace ok
  rw [← same]
  exact tracked.issuedAt _ low high

theorem configuredTrace {depth : Nat} (code : layout p = true) (entry : clearEntry p = true)
    (rows : Roster r)
    (ran : schedule p b (configured p a depth minimum slice b k o) xs r = some t) :
    ∃ es, Log (configured p a depth minimum slice b k o) r es t ∧
      es.map Prod.fst = xs.map Prod.fst ∧ Tracked p b r.tasks.next es t := by
  obtain ⟨es,path,same⟩ := scheduledLog configuredCells ran .start
  exact ⟨es,path,same,configuredTrack code entry rows path⟩

#print axioms configuredTrace
#print axioms scheduledLog
#print axioms checkedTrace
#print axioms checkedCounts

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
