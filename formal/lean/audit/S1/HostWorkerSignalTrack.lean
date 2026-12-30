import HostWorkerSignalTask

/-! Preserve the worker account through all intervening turns. This
    proof applies to any selection log from a live or retired worker
    account and does not assume that the worker will be selected. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (CellOps Log)
open Duration (ListenerRules Meter Events scheduledLog Fresh)
variable {r t : Table} {i n : Nat} {base : Mutex.Machine}
    {xs : Events} {choices : List (Nat × Bool)}

theorem cells (ops : CellOps p b base) : CellOps p b (retiring p b base) := by
  intro w
  rcases checked p b base w with same|⟨_,go,_⟩
  · rw [same]
    exact ops w
  rw [go]
  exact ⟨trivial,trivial⟩

theorem logBound (law : ListenerRules p b base) (prior : Meter p b i n r)
    (turns : Log (retiring p b base) r xs t) : Meter p b i (n + Duration.count i xs) t := by
  induction turns with
  | start => exact prior
  | @record _ _ j _ _ _ _ active fire ih =>
    rw [Duration.counted,← Nat.add_assoc]
    by_cases eq : i = j
    · subst j
      rw [if_pos rfl]
      exact measured ih law active fire
    rw [if_neg eq,Nat.add_zero]
    exact ih.other eq fire

theorem replay (law : ListenerRules p b base) (ops : CellOps p b base)
    (prior : Meter p b i n r)
    (ran : Duration.schedule p b (retiring p b base) choices r = some t) :
    Meter p b i (n + (choices.map Prod.fst).count i) t ∧
    n + (choices.map Prod.fst).count i ≤ b.steps := by
  obtain ⟨ys,log,same⟩ := scheduledLog (cells ops) ran .start
  have result := logBound law prior log
  simp only [List.nil_append,Duration.count,same] at result
  exact ⟨result,result.limit⟩

theorem fromBirth (law : ListenerRules p b base) (ops : CellOps p b base)
    (slot : i < r.tasks.next) (live : r.tasks.read i = some (.live 14 w))
    (born : Fresh p w) (ran : Duration.schedule p b (retiring p b base) choices r = some t) :
    Meter p b i ((choices.map Prod.fst).count i) t := by
  have initial : Meter p b i 0 r := .inl ⟨rfl,slot,w,live,born⟩
  simpa only [Nat.zero_add] using (replay law ops initial ran).1


#print axioms cells
#print axioms logBound
#print axioms replay
#print axioms fromBirth
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
