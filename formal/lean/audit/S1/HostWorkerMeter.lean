import HostWorkerIssued

/-! Track a worker from allocation, charging its first selection
    and every later one. Selections of a different slot leave both
    the account and the unstarted child intact. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

variable {a : HostBox.Request emptyObs} {minimum slice k g : Nat}
    {o : Heap.Oracle} {act : Mutex.Act}

def WorkerAgreement (m : Mutex.Machine) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b : Raw.Budget) (k : Nat) (o : Heap.Oracle) : Prop :=
  ∀ w, w.ctrl.live.fid ≠ 10 →
    m.dispatch w = (service p a minimum slice b k o).dispatch w

def Meter (p : Schema.Program) (b : Raw.Budget) (i n : Nat) (r : Table) : Prop :=
  (n = 0 ∧ i < r.tasks.next ∧ ∃ c, r.tasks.read i = some (.live 14 c) ∧ Fresh p c) ∨
    (0 < n ∧ Account b i 14 0 n r ∧ Active i 14 r)

theorem Meter.other (h : Meter p b i n r) (ne : i ≠ j)
    (fire : Tasks.Fire m r j g act (.running t)) : Meter p b i n t := by
  rcases h with ⟨rfl,prior,w,live,fresh⟩|⟨pos,paid,active⟩
  · obtain ⟨bound,same⟩ := frame prior ne fire
    rcases same with eq|⟨_,_,_,was⟩
    · exact .inl ⟨rfl,bound,w,eq.trans live,fresh⟩
    rw [live] at was
    cases was
  exact .inr ⟨pos,paid.other ne fire,keep paid.1 ne active fire⟩

theorem Meter.own (h : Meter p b i n r) (code : layout p = true) (entry : clearEntry p = true)
    (live : r.tasks.read i = some (.live tag q))
    (agree : WorkerAgreement m p a minimum slice b k o)
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) : Meter p b i (n+1) t := by
  have bound := fun high => next high fire
  rcases h with ⟨rfl,prior,w,read,fresh⟩|⟨_,paid,active⟩
  · cases Option.some.inj (read.symm.trans live)
    have issued := bound prior
    rw [agree q (by rw [(fresh.initial entry).1];decide),
      fresh.dispatch entry a minimum slice b k o] at fire
    split at fire <;> try cases fire
    rename_i v prepared
    obtain ⟨worker,tick,time⟩ := provisionedWorker prepared
    right
    refine ⟨Nat.zero_lt_succ _,⟨issued,.inl ⟨v,?_,by omega,fun _ => by omega⟩⟩,?_⟩
    · simp [Tasks.Pool.resume,Tasks.Table.put]
    intro u hit
    simp [Tasks.Pool.resume,Tasks.Table.put] at hit
    subst u
    exact worker
  cases paid.tagged live
  have retained := active q live
  rw [agree q (by rw [retained.actor];decide),retained.transparent code a minimum slice b k o] at fire
  exact .inr ⟨Nat.zero_lt_succ _,paid.own live fire,fun _ hit => stable code retained fire hit⟩

theorem Meter.limit (h : Meter p b i n r) : n ≤ b.steps := by
  rcases h with ⟨rfl,_⟩|⟨pos,paid,_⟩
  · exact Nat.zero_le _
  simpa using paid.limit pos

theorem Meter.done {x : Raw.Full.Value} (h : Meter p b i n r)
    (done : r.tasks.read i = some (.done tag x)) :
    tag = 14 ∧ x = Raw.Full.unit ∧ 0 < n ∧ n+6 ≤ b.steps := by
  rcases h with ⟨_,_,_,live,_⟩|⟨pos,paid,_⟩
  · rw [done] at live
    cases live
  rcases paid.2 with ⟨_,live,_⟩|⟨gone,time⟩
  · rw [done] at live
    cases live
  simp [done] at gone
  exact ⟨gone.1,gone.2,pos,by omega⟩

#print axioms Meter.other
#print axioms Meter.own
#print axioms Meter.limit
#print axioms Meter.done

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
