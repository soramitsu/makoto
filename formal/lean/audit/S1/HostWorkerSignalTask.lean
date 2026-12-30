import HostWorkerSignalWake
import HostWorkerRecheck
import HostTaskGrowth

/-! Project successful notification and retirement onto the task
    table. The scheduler still selects the task. Only the selected
    worker may finish and the wake is recorded separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Duration (ListenerRules Meter Issues)
variable {r t : Table} {i tag n : Nat} {base : Mutex.Machine}

def action (p : Schema.Program) (b : Raw.Budget) (w : Start) : Mutex.Act → Mutex.Act
  | .fault .invalid => if (finish p b w).isSome then .ret Raw.Full.unit else .fault .invalid
  | act => act

def retiring (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) : Mutex.Machine :=
  {base with dispatch := fun q => action p b q (base.dispatch q)}

theorem checked (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine) (w : Start) :
    (retiring p b base).dispatch w = base.dispatch w ∨
    base.dispatch w = .fault .invalid ∧ (retiring p b base).dispatch w = .ret Raw.Full.unit ∧
    ∃ z, finish p b w = some z := by
  simp only [retiring,action]
  split
  · rename_i h
    split
    · exact .inr ⟨h,rfl,Option.isSome_iff_exists.mp (by assumption)⟩
    exact .inl h.symm
  exact .inl rfl

def done (r : Table) (i : Nat) := {r with tasks := r.tasks.put i (some (.done 14 Raw.Full.unit))}

theorem completion (live : r.tasks.read i = some (.live 14 w)) (worker : i ≠ 1)
    (old : base.dispatch w = .fault .invalid) (last : finish p b w = some z) :
    let service := retiring p b base
    (∀ out, Tasks.Fire service r i 14 (service.dispatch w) out ↔ out = .running (done r i)) ∧
    Tasks.Step service (.running r) (.running (done r i)) ∧
    (∀ j, j ≠ i → (done r i).tasks.read j = r.tasks.read j) ∧
    (done r i).tasks.read i = some (.done 14 Raw.Full.unit) ∧
    ∀ stage, ∃ c m, send p b w (Listener.Positive.status stage) =
      some (c,m,Listener.Positive.status (EchoWake.post stage)) ∧ Retired p b w c m z := by
  intro service
  have go : service.dispatch w = .ret Raw.Full.unit := by
    simp [service,retiring,action,old,last]
  have fire : Tasks.Fire service r i 14 (service.dispatch w) (.running (done r i)) := by
    rw [go]
    exact .finish worker
  refine ⟨?_,.schedule live fire,?_,?_,?_⟩
  · intro out
    constructor
    · rw [go]
      intro step
      cases step with
      | exit entry => exact False.elim (worker entry)
      | finish => rfl
    rintro rfl
    exact fire
  · intro j ne
    simp [done,Tasks.Table.put,ne]
  · simp [done,Tasks.Table.put]
  intro stage
  obtain ⟨⟨c,m⟩,post,endAt⟩ := Option.bind_eq_some_iff.mp last
  exact ⟨c,m,(stages post stage 0).1,retired endAt⟩

theorem measured (h : Meter p b i n r) (law : ListenerRules p b base)
    (live : r.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire (retiring p b base) r i tag ((retiring p b base).dispatch w)
      (.running t)) : Meter p b i (n+1) t := by
  rcases checked p b base w with same|⟨_,go,z,last⟩
  · rw [same] at fire
    exact h.advance law live (Constructor.Entry.Dispatch.Rules.Levels.Growth.transfer
      (m := retiring p b base) rfl fire)
  obtain ⟨⟨c,m,ready,_⟩,cost,paid⟩ := finished last
  rcases h with ⟨_,_,_,read,fresh⟩|⟨_,account,_⟩
  · cases Option.some.inj (read.symm.trans live)
    have actor := (fresh.initial law.entry).1
    rw [ready.worker] at actor
    contradiction
  cases account.tagged live
  obtain ⟨prior,(⟨v,read,lower,_⟩|⟨gone,_⟩)⟩ := account
  · cases Option.some.inj (read.symm.trans live)
    rw [go] at fire
    cases fire
    refine .inr ⟨Nat.zero_lt_succ _,⟨prior,.inr ⟨.inr ?_,by omega⟩⟩,?_⟩
    · simp [Tasks.Table.put]
    intro u h
    simp [Tasks.Table.put] at h
  rw [live] at gone
  rcases gone with h|h <;> cases h


#print axioms checked
#print axioms completion
#print axioms measured
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
