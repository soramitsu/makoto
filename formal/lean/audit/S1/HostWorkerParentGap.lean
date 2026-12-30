import HostWorkerPace
import HostWorkerConfigured

/-! Every sufficiently long successful continuation must schedule
    the listener. This result assumes no scheduler fairness and gives
    no permission to skip blocked or faulting actions. -/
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
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log logExists freshPool firstRoster)
variable {a : HostBox.Request emptyObs} {minimum slice depth k : Nat}
    {o : Heap.Oracle} {xs ys : Events}

theorem Single.start (q : Start) : Single (freshPool q) := ⟨(firstRoster q).toRoster,rfl⟩

theorem Single.before (s : Clock.Setup) : Single s.before :=
  ⟨⟨Nat.le_refl _,s.alone.2 _ (by decide),⟨s.launch,s.alone.1⟩,
    fun _ low high => False.elim (Nat.not_lt_of_ge low high),
    fun i bound => s.alone.2 i (by change 2 ≤ i at bound; omega)⟩,rfl⟩

theorem standard (code : layout p = true) (entry : clearEntry p = true) :
    ListenerRules p b (service p a minimum slice b k o) :=
  compatible code entry (a := a) (minimum := minimum) (slice := slice) (k := k) (o := o)
    (fun _ _ => rfl) issued

theorem variableDepth (code : layout p = true) (entry : clearEntry p = true) :
    ListenerRules p b (configured p a depth minimum slice b k o) :=
  compatible code entry configuredAgreement configuredIssued

theorem concat (before : Log m r xs t) (after : Log m t ys u) : Log m r (xs ++ ys) u := by
  induction after with
  | start => simpa using before
  | record _ active fire ih =>
    rw [← List.append_assoc]
    exact .record ih active fire

theorem ListenerRules.noGrowth (law : ListenerRules p b m) (one : Single r)
    (before : Log m r xs t) (after : Log m t ys u) (quiet : count 1 ys = 0) :
    u.tasks.next = t.tasks.next := by
  induction after with
  | start => rfl
  | @record z w j g v es prior active fire ih =>
    rw [counted] at quiet
    have other : j ≠ 1 := by
      rintro rfl
      rw [if_pos rfl] at quiet
      omega
    have tracked := law.track one (concat before prior)
    exact (tracked.unchanged law other active fire).trans (ih (by omega))

theorem ListenerRules.gap (law : ListenerRules p b m) (one : Single r)
    (before : Log m r xs t) (after : Log m t ys u) (quiet : count 1 ys = 0) :
    ys.length + (xs.length - count 1 xs) ≤ (t.tasks.next-2)*b.steps := by
  have cap := law.total one (concat before after)
  have same : count 1 (xs ++ ys) = count 1 xs := by
    simp only [count,List.map_append,List.count_append] at quiet ⊢
    rw [quiet,Nat.add_zero]
  rw [List.length_append,law.noGrowth one before after quiet,same] at cap
  have used : count 1 xs ≤ xs.length := by
    unfold count
    simpa using (List.count_le_length (a := 1) (l := xs.map Prod.fst))
  omega

theorem ListenerRules.parentTurn (law : ListenerRules p b m)
    (prior : Tasks.Reachable m (Tasks.initial 10 q) (.running t)) (suffix : Log m t ys u)
    (long : (t.tasks.next-2)*b.steps < ys.length) : 1 ∈ ys.map Prod.fst := by
  obtain ⟨es,before⟩ := logExists prior
  apply Classical.byContradiction
  intro absent
  have bound := law.gap (Single.start q) before suffix (List.count_eq_zero_of_not_mem absent)
  omega

#print axioms Single.start
#print axioms Single.before
#print axioms standard
#print axioms variableDepth
#print axioms concat
#print axioms ListenerRules.noGrowth
#print axioms ListenerRules.gap
#print axioms ListenerRules.parentTurn

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
