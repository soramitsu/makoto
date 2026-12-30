import HostWorkerMeter
import HostTaskClockFork

/-! All workers issued during any one successful scheduler trace.
    No preselection of a worker, no concrete allocation policy, no
    finite worker list and no assumptions on the retry inputs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster Log mutation logExists)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage
variable {a : HostBox.Request emptyObs} {minimum slice k : Nat}
    {o : Heap.Oracle} {xs : Events}

structure Tracked (p : Schema.Program) (b : Raw.Budget) (lo : Nat) (xs : Events)
    (t : Table) : Prop where
  rows : Roster t
  future : ∀ i, t.tasks.next ≤ i → count i xs = 0
  issuedAt : ∀ i, lo ≤ i → i < t.tasks.next → Meter p b i (count i xs) t

theorem trackUsing (code : layout p = true) (entry : clearEntry p = true)
    (agree : WorkerAgreement m p a minimum slice b k o)
    (births : ∀ q, Issues p q (m.dispatch q)) (rows : Roster r) (log : Log m r xs t) :
    Tracked p b r.tasks.next xs t := by
  induction log with
  | start =>
    refine ⟨rows,fun _ _ => rfl,?_⟩
    intro _ low high
    omega
  | @record u z j g w ys before active fire ih =>
    have high := (ih.rows.active active).2.1
    have allowed := births w
    have delta := mutation allowed.2 high fire
    have grow : u.tasks.next ≤ z.tasks.next := by
      rcases delta.next with ⟨same,_⟩|⟨inc,_⟩ <;> omega
    refine ⟨delta.forward ih.rows active,?_,?_⟩
    · intro i bound
      rw [counted,if_neg (show i ≠ j by omega),Nat.add_zero]
      exact ih.future _ (by omega)
    intro i low bound
    rw [counted]
    by_cases old : i < u.tasks.next
    · have paid := ih.issuedAt i low old
      by_cases self : i = j
      · subst i
        rw [if_pos rfl]
        exact paid.own code entry active agree fire
      rw [if_neg self,Nat.add_zero]
      exact paid.other self fire
    rcases delta.next with ⟨same,_⟩|⟨inc,c,f,spawn,_,added⟩
    · omega
    have eq : i = u.tasks.next := by omega
    subst i
    rw [if_neg (by omega),Nat.add_zero,ih.future _ (Nat.le_refl _)]
    have fresh := allowed.1
    rw [spawn] at fresh
    exact .inl ⟨rfl,bound,c,added,fresh⟩

theorem track (code : layout p = true) (entry : clearEntry p = true)
    (rows : Roster r) (log : Log (service p a minimum slice b k o) r xs t) :
    Tracked p b r.tasks.next xs t :=
  trackUsing code entry (p := p) (a := a) (minimum := minimum) (slice := slice) (k := k)
    (o := o) (fun _ _ => rfl) issued rows log

theorem beforeLaunch (code : layout p = true) (entry : clearEntry p = true) {s : Clock.Setup}
    (log : Log (service p a minimum slice b k o) s.before xs t) :
    Tracked p b 2 xs t := by
  have rows : Roster s.before :=
    ⟨Nat.le_refl _,s.alone.2 _ (by decide),⟨s.launch,s.alone.1⟩,
      fun _ low high => False.elim (Nat.not_lt_of_ge low high),
      fun i bound => s.alone.2 i (by change 2 ≤ i at bound; omega)⟩
  exact track code entry rows log

theorem fromInitial (code : layout p = true) (entry : clearEntry p = true)
    (path : Tasks.Reachable (service p a minimum slice b k o)
      (Tasks.initial 10 q) (.running t)) :
    ∃ xs, Log (service p a minimum slice b k o)
      (Constructor.Entry.Dispatch.Rules.Levels.Rounds.freshPool q) xs t ∧ Tracked p b 2 xs t := by
  obtain ⟨xs,log⟩ := logExists path
  exact ⟨xs,log,track code entry
    (Constructor.Entry.Dispatch.Rules.Levels.Rounds.firstRoster q).toRoster log⟩

#print axioms trackUsing
#print axioms track
#print axioms beforeLaunch
#print axioms fromInitial

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
