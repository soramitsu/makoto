import DataCallCapacityRun

/-! The only short-budget outcome of the capacity caller is limit. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

variable (a : Input) (b : Budget)
variable {c z : Config Window} {s t : State} {n : Nat} {adv : Advice}

def Cut (r : Result) : Prop := ∃ site ticks, r = .rejected .limit site ticks

theorem short (stop : n = 0 ∨ spent machine b c = true) :
    Cut (drive machine engine p entry b n c s) := by
  cases n with
  | zero => exact ⟨_,_,rfl⟩
  | succ n =>
    have no := stop.resolve_left (by omega)
    rw [drive,if_pos no]
    exact ⟨_,_,rfl⟩

theorem earlier {pc : Nat}
    (spentAt : b.steps ≤ pc → spent machine b c = true)
    (go : pc < b.steps → spent machine b c = false ∧
      (step machine p b adv c).status = .running ∧ (step machine p b adv c).state = z)
    (effect : effectAt machine engine p entry s c.live.stack = .ok {data := t,advice := adv})
    (okay : engine.shape p entry t = true)
    (later : ∀ m, n = m+1 → pc < b.steps → Cut (drive machine engine p entry b m z t)) :
    Cut (drive machine engine p entry b n c s) := by
  by_cases full : b.steps ≤ pc
  · exact short b (.inr (spentAt full))
  have gas : pc < b.steps := by omega
  cases n with
  | zero => exact short b (.inl rfl)
  | succ m =>
    obtain ⟨no,status,next⟩ := go gas
    obtain ⟨site,ticks,cut⟩ := later m rfl gas
    rw [turn b no status next effect okay,cut]
    exact ⟨site,ticks,rfl⟩

theorem early {k : Nat} (pc : k < 3)
    (effect : effectAt machine engine p entry s (cfg k).live.stack = .ok {data := t})
    (okay : engine.shape p entry t = true)
    (later : ∀ m, n = m+1 → k < b.steps → Cut (drive machine engine p entry b m (cfg (k+1)) t)) :
    Cut (drive machine engine p entry b n (cfg k) s) := by
  refine earlier b (adv := {}) (pc := k) ?_ ?_ effect okay later
  · intro gas
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [spent,cfg,machine,Raw.advance,body,gas]
  · intro gas
    obtain ⟨no,status⟩ := enough b pc gas
    exact ⟨no,status,guardStep b pc⟩

theorem cutoff (missing : b.depth = 0 ∨ b.steps < cost a ∨ n < cost a) :
    Cut (entryAt 256 wire 2 a.values b n) := by
  rw [entryRead decoded]
  by_cases depth : b.depth = 0
  · unfold enter
    rw [if_pos depth]
    exact ⟨0,0,rfl⟩
  rw [starts (begins a (b := b) (by omega))]
  refine early b (by decide) (measure a b) (shapeMeasured a b) ?_
  intro m eq1 _
  refine early b (by decide) (queried a b) (shapeQueried a b) ?_
  intro k eq2 _
  refine early b (by decide) (compare a b) (shapeGuarded a b) ?_
  intro r eq3 _
  refine earlier b (pc := 3) (z := arm a.room 0) ?_ ?_ (test a b) (shapeGuarded a b) ?_
  · intro gas
    simp [spent,cfg,machine,Raw.advance,body,gas]
  · intro gas
    obtain ⟨no,running⟩ := decideArm a b gas
    exact ⟨no,running,choose b running⟩
  intro u eq4 _
  cases which : a.room with
  | false =>
    have price : cost a = 5 := by simp [cost,which]
    apply short
    simp [spent,arm,machine,Raw.advance,keep]
    omega
  | true =>
    have price : cost a = 6 := by simp [cost,which]
    refine earlier b (pc := 4) (adv := {}) (z := arm true 1) ?_ ?_ (pushed a b which) (shapeFinal a b) ?_
    · intro gas
      simp [spent,arm,machine,Raw.advance,add,gas]
    · intro gas
      obtain ⟨no,running⟩ := enterPush b gas
      exact ⟨no,running,armStep b⟩
    intro v eq5 _
    apply short
    simp [spent,arm,machine,Raw.advance,add]
    omega

#print axioms cutoff

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
