import HostWorkerTurns
import HostTaskRoundTally

/-! A parent or sibling can reap a retired worker, but an allocated
    slot stays below the fresh identifier and can never be recycled.
    Count only dispatches of the selected worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

variable {act : Mutex.Act} {k start : Nat}

theorem frame (prior : i < r.tasks.next) (other : i ≠ j)
    (fire : Tasks.Fire m r j tag act (.running t)) :
    i < t.tasks.next ∧
      (t.tasks.read i = r.tasks.read i ∨
        (t.tasks.read i = none ∧ ∃ tag x, r.tasks.read i = some (.done tag x))) := by
  cases fire <;> simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,
    Tasks.Table.push,other,Nat.ne_of_lt prior,prior,Nat.lt_succ_of_lt prior]
  rename_i target child _ x done
  by_cases same : i = target
  · subst i
    exact .inr ⟨fun h => False.elim (h rfl),child,x,done⟩
  exact .inl (fun h => False.elim (same h))

theorem next (prior : i < r.tasks.next)
    (fire : Tasks.Fire m r i tag act (.running t)) : i < t.tasks.next := by
  cases fire <;> first | exact prior | exact Nat.lt_succ_of_lt prior

def Account (b : Raw.Budget) (i tag start n : Nat) (t : Table) : Prop :=
  i < t.tasks.next ∧
  ((∃ v, t.tasks.read i = some (.live tag v) ∧ start+n ≤ v.ctrl.ticks ∧
       (0 < n → v.ctrl.ticks ≤ b.steps)) ∨
    ((t.tasks.read i = none ∨ t.tasks.read i = some (.done tag Raw.Full.unit)) ∧
       start+n+6 ≤ b.steps))

theorem beginAt (prior : i < r.tasks.next) (live : r.tasks.read i = some (.live tag q))
    (b : Raw.Budget) : Account b i tag q.ctrl.ticks 0 r :=
  ⟨prior,.inl ⟨q,live,Nat.le_refl _,fun h => False.elim (Nat.lt_irrefl _ h)⟩⟩

theorem Account.other (h : Account b i tag start n r) (ne : i ≠ j)
    (fire : Tasks.Fire m r j k act (.running t)) : Account b i tag start n t := by
  obtain ⟨prior,keep⟩ := frame h.1 ne fire
  refine ⟨prior,?_⟩
  rcases keep with eq|⟨gone,_,_,was⟩
  · rw [eq];exact h.2
  rcases h.2 with ⟨_,active,_⟩|⟨_,time⟩
  · rw [was] at active
    cases Option.some.inj active
  exact .inr ⟨.inl gone,time⟩

theorem Account.own (h : Account b i tag start n r) (live : r.tasks.read i = some (.live k q))
    (fire : Tasks.Fire m r i k (Rounds.action p b q) (.running t)) :
    Account b i tag start (n+1) t := by
  refine ⟨next h.1 fire,?_⟩
  rcases h.2 with ⟨_,atRow,atLeast,_⟩|⟨done,_⟩
  · cases Option.some.inj (atRow.symm.trans live)
    rcases turn fire with ⟨v,resume,after,time⟩|⟨endAt,time⟩
    · exact .inl ⟨v,resume,by omega,fun _ => time⟩
    exact .inr ⟨.inr endAt,by omega⟩
  rw [live] at done
  simp at done

theorem Account.limit (h : Account b i tag start n r) (pos : 0 < n) : start+n ≤ b.steps := by
  rcases h.2 with ⟨_,_,lower,upper⟩|⟨_,time⟩
  · exact Nat.le_trans lower (upper pos)
  omega

#print axioms frame
#print axioms next
#print axioms beginAt
#print axioms Account.other
#print axioms Account.own
#print axioms Account.limit

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
