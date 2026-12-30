import HostWorkerFrame
import HostWorkerService

/-! Project the actual scheduler log onto one worker. Either every
    such selection was charged, or the same log contains a specific
    unsupported dispatch with its prefix, firing and remaining suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log)
abbrev Events := List (Nat × Mutex.Act)
variable {xs : Events} {gate : Start → Bool} {start k : Nat}

def count (i : Nat) (xs : Events) := (xs.map Prod.fst).count i

theorem counted (i j : Nat) (xs : Events) (act : Mutex.Act) :
    count i (xs ++ [(j,act)]) = count i xs + if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp [count]
  simp [count,h,Ne.symm h]

def Gap (b : Raw.Budget) (m : Mutex.Machine) (gate : Start → Bool)
    (r : Table) (i tag start : Nat) (xs : Events) (u : Table) : Prop :=
  ∃ before after s t q,
    xs = before ++ [(i,m.dispatch q)] ++ after ∧
    Log m r before s ∧ Account b i tag start (count i before) s ∧
    s.tasks.read i = some (.live tag q) ∧ gate q = false ∧
    Tasks.Fire m s i tag (m.dispatch q) (.running t) ∧ Log m t after u

theorem Gap.extend (gap : Gap b m gate r i tag start xs t)
    (active : t.tasks.read j = some (.live k q))
    (fire : Tasks.Fire m t j k (m.dispatch q) (.running u)) :
    Gap b m gate r i tag start (xs ++ [(j,m.dispatch q)]) u := by
  obtain ⟨before,after,s,w,v,rfl,left,paid,live,bad,go,right⟩ := gap
  exact ⟨before,after ++ [(j,m.dispatch q)],s,w,v,by simp,left,paid,live,bad,go,
    .record right active fire⟩

theorem Account.tagged (h : Account b i tag start n r)
    (live : r.tasks.read i = some (.live k q)) : tag = k := by
  rcases h.2 with ⟨_,prior,_⟩|⟨gone,_⟩
  · cases Option.some.inj (prior.symm.trans live);rfl
  simp [live] at gone

theorem account (log : Log m r xs t) (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q))
    (atSite : ∀ w, gate w = true → m.dispatch w = Rounds.action p b w) :
    Account b i tag q.ctrl.ticks (count i xs) t ∨ Gap b m gate r i tag q.ctrl.ticks xs t := by
  induction log with
  | start => exact .inl (beginAt prior live b)
  | @record u z j k v ys before active fire ih =>
    rcases ih with paid|gap
    · by_cases own : i = j
      · subst j
        cases paid.tagged active
        cases checked : gate v with
        | true =>
          left
          rw [counted,if_pos rfl]
          rw [atSite v checked] at fire
          exact paid.own active fire
        | false => exact .inr ⟨ys,[],u,z,v,by simp,before,paid,active,checked,fire,.start⟩
      left
      rw [counted,if_neg own,Nat.add_zero]
      exact paid.other own fire
    exact .inr (gap.extend active fire)

theorem model (log : Log (Rounds.model p b) r xs t) (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q)) : Account b i tag q.ctrl.ticks (count i xs) t := by
  rcases account (gate := fun _ => true) (p := p) (b := b) log prior live (fun _ _ => rfl) with ok|gap
  · exact ok
  obtain ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ := gap
  contradiction

theorem listener {a : HostBox.Request emptyObs} {minimum slice k : Nat} {o : Heap.Oracle}
    (log : Log (service p a minimum slice b k o) r xs t)
    (prior : i < r.tasks.next) (live : r.tasks.read i = some (.live tag q)) :
    let m := service p a minimum slice b k o
    Account b i tag q.ctrl.ticks (count i xs) t ∨
      Gap b m (site p a.budget.depth) r i tag q.ctrl.ticks xs t :=
  account (p := p) log prior live (fun _ ok => direct ok b k minimum slice o)

#print axioms counted
#print axioms Gap.extend
#print axioms Account.tagged
#print axioms account
#print axioms model
#print axioms listener

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
