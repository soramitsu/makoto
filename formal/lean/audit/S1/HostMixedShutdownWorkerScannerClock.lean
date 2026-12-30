import HostMixedShutdownWorkerScannerOutcome

/-! The nested replay spends only real ticks. Its finite search offset
    is paid by exactly the same potential as continuous lookup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Cursor} {m u v : Mem} {s t : Store} {a : Raw.Advice}

theorem clock (now : c.ticks ≤ worker.steps) (room : spent Raw.machine worker c = false)
    (go : (Raw.step Raw.machine p worker a c).status = .running) :
    c.ticks ≤ (Raw.step Raw.machine p worker a c).state.ticks ∧
      (Raw.step Raw.machine p worker a c).state.ticks ≤ worker.steps := by
  cases top : c.live.stack with
  | nil => simp [Raw.step,top,Raw.dispatch,Raw.stop] at go
  | cons h k =>
    simp only [Raw.step,top,Raw.dispatch] at go ⊢
    cases h with
    | loop l phase =>
      cases phase <;> simp only [Raw.phaseStep,Raw.moving,Raw.Config.set,Raw.stop]
      · have : c.ticks < worker.steps := by simpa [spent,top] using room
        split <;> exact ⟨Nat.le_succ _,this⟩
      · split <;> first | exact ⟨Nat.le_refl _,now⟩ | split <;> exact ⟨Nat.le_refl _,now⟩
      · exact ⟨Nat.le_refl _,now⟩
    | block w =>
      dsimp only
      cases found : Raw.machine.fetch w with
      | none => exact ⟨Nat.le_refl _,now⟩
      | some pair =>
        have : c.ticks < worker.steps := by simpa [spent,top,found] using room
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        split
        · exact ⟨Nat.le_refl _,now⟩
        · split
          · exact ⟨Nat.le_succ _,this⟩
          · rw [(Raw.actionCost ..).2]
            exact ⟨Nat.le_succ _,this⟩

theorem Trail.inTime (h : Trail p g worker c m d u) (start : c.ticks ≤ worker.steps) :
    c.ticks ≤ d.ticks ∧ d.ticks ≤ worker.steps := by
  induction h with
  | stop => exact ⟨Nat.le_refl _,start⟩
  | next _ _ room _ go same _ ih =>
    have now := clock start room go
    rw [same] at now
    exact ⟨Nat.le_trans now.1 (ih now.2).1,(ih now.2).2⟩

#print axioms clock
#print axioms Trail.inTime
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
