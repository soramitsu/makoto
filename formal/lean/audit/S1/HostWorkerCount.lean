import HostWorkerReplay

/-! For any listener settings and allocation policy, bound the
    worker dispatch count by its own clock. A retired worker needs
    six further ticks beyond this count for drops and return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log CellOps)
variable {a : HostBox.Request emptyObs} {depth minimum slice k start : Nat}
    {o : Heap.Oracle} {xs : List (Nat × Bool)} {ys : Events}

theorem countedRun (ops : CellOps p b m)
    (worker : ∀ w, site p depth w = true → m.dispatch w = Rounds.action p b w)
    (ok : replay p depth b m i xs t = some u)
    (prior : Log m r ys t) (paid : Account b i tag start n t) :
    ∃ events, Log m r (ys ++ events) u ∧ events.map Prod.fst = xs.map Prod.fst ∧
      Account b i tag start (n + (xs.map Prod.fst).count i) u := by
  induction xs generalizing n t ys with
  | nil =>
    cases ok
    exact ⟨[],by simpa using prior,rfl,by simpa using paid⟩
  | cons move rest ih =>
    obtain ⟨j,yes⟩ := move
    obtain ⟨z,g,w,active,hit,fire,ran⟩ := chosenStep ok ops
    have updated : Account b i tag start (n + if i = j then 1 else 0) z := by
      by_cases eq : i = j
      · subst j
        rw [if_pos rfl]
        rw [worker w (hit rfl)] at fire
        exact paid.own active fire
      rw [if_neg eq,Nat.add_zero]
      exact paid.other eq fire
    obtain ⟨es,path,same,finish⟩ := ih ran (.record prior active fire) updated
    refine ⟨(j,m.dispatch w)::es,by simpa [List.append_assoc] using path,
      by simp [same],?_⟩
    by_cases equal : i = j
    · subst j
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using finish
    simpa [equal,Ne.symm equal] using finish

theorem replayed (prior : i < r.tasks.next) (live : r.tasks.read i = some (.live tag q))
    (ok : replay p a.budget.depth b (service p a minimum slice b k o) i xs r = some t) :
    let m := service p a minimum slice b k o
    (∃ events, Log m r events t ∧ events.map Prod.fst = xs.map Prod.fst) ∧
    Account b i tag q.ctrl.ticks ((xs.map Prod.fst).count i) t := by
  obtain ⟨es,h,same,charged⟩ := countedRun (cells _ _ _ _ _ _ _)
    (fun _ hit => direct hit _ _ _ _ _) ok .start (beginAt prior live b)
  exact ⟨⟨es,h,same⟩,by simpa using charged⟩

theorem overBudget (prior : i < r.tasks.next) (live : r.tasks.read i = some (.live tag q))
    (selected : 0 < (xs.map Prod.fst).count i)
    (short : b.steps < q.ctrl.ticks + (xs.map Prod.fst).count i)
    (p : Schema.Program) (a : HostBox.Request emptyObs) (minimum slice k : Nat) (o : Heap.Oracle) :
    replay p a.budget.depth b (service p a minimum slice b k o) i xs r = none := by
  cases run : replay p a.budget.depth b (service p a minimum slice b k o) i xs r with
  | none => rfl
  | some t =>
    have bound := (replayed prior live run).2.limit selected
    omega

theorem retirement (prior : i < r.tasks.next) (live : r.tasks.read i = some (.live tag q))
    (ok : replay p a.budget.depth b (service p a minimum slice b k o) i xs r = some t)
    (retired : t.tasks.read i = none ∨ ∃ v, t.tasks.read i = some (.done tag v)) :
    q.ctrl.ticks + (xs.map Prod.fst).count i + 6 ≤ b.steps := by
  rcases (replayed prior live ok).2.2 with ⟨v,active,_⟩|⟨_,paid⟩
  · simp [active] at retired
  exact paid

theorem excess {events : Events} (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q))
    (log : Log (service p a minimum slice b k o) r events t)
    (selected : 0 < count i events) (short : b.steps < q.ctrl.ticks + count i events) :
    Gap b (service p a minimum slice b k o) (site p a.budget.depth) r i tag q.ctrl.ticks events t := by
  rcases listener log prior live with accounted|openSite
  · exact False.elim (Nat.not_lt_of_le (accounted.limit selected) short)
  exact openSite

#print axioms retirement
#print axioms excess
#print axioms countedRun
#print axioms replayed
#print axioms overBudget

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
