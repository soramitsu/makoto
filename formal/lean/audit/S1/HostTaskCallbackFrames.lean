import HostTaskCallback
import HostTaskPeak

/-! Use the frame maximum as a two-valued indicator of a forbidden
    declaration. A callback starts at zero. Saving and restoring callers
    cannot raise the maximum, even with arbitrary primitive advice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Raw
variable {s : Raw.Config Window} {a : Advice} {tape : List Advice}

def Clear (p : Schema.Program) (i : Nat) : Prop :=
  ∃ f, p.fns[i]? = some f ∧ Restricted f

def risk (p : Schema.Program) (i : Nat) : Nat :=
  if (p.fns[i]?).any (fun f => !f.mayDiverge &&
      f.effects.all (fun e => decide (e = Schema.Effect.Alloc))) then 0 else 1

theorem safe : risk p i = 0 ↔ Clear p i := by
  simp [risk,Clear,Restricted,Option.any_eq_true,List.all_eq_true]

theorem along (ok : inspect p = true) (chain : Chain p i j) : risk p j ≤ risk p i := by
  by_cases zero : risk p i = 0
  · obtain ⟨_,slot,quiet⟩ := safe.mp zero
    rw [safe.mpr (descendants ok chain slot quiet)]
    exact Nat.zero_le _
  have : risk p j ≤ 1 := by unfold risk; split <;> decide
  omega

theorem enter (init : Raw.beginAt Raw.machine p i = some s) (clear : Clear p i) :
    peak (risk p) s = 0 := by
  have zero := safe.mpr clear
  unfold Raw.beginAt at init
  obtain ⟨f,slot,_⟩ := clear
  cases code : f.body with
  | none => simp [slot,code] at init
  | some block =>
    simp [slot,code] at init
    subst s
    simp [peak,suspended,Raw.start,zero]

theorem ceiling (ok : inspect p = true) (src : Sourced p s) :
    peak (risk p) (Raw.run Raw.machine p b s tape).2 ≤ peak (risk p) s := by
  induction tape generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tail ih =>
    rw [Raw.run]
    split
    · exact Nat.le_trans (ih src.step) (src.ceiling (along ok))
    exact src.ceiling (along ok)

theorem allSaved {frames : List (Raw.Frame Window)}
    (zero : suspended (risk p) frames = 0) : ∀ v ∈ frames, Clear p v.fid := by
  induction frames with
  | nil => simp
  | cons v frames ih =>
    have both := Nat.max_le.mp (Nat.le_of_eq zero)
    exact List.forall_mem_cons.mpr ⟨safe.mp (Nat.eq_zero_of_le_zero both.1),
      ih (Nat.eq_zero_of_le_zero both.2)⟩

def Protected (p : Schema.Program) (s : Raw.Config Window) :=
  Sourced p s ∧ Clear p s.live.fid ∧ ∀ v ∈ s.saved, Clear p v.fid

theorem execution (ok : inspect p = true) (init : Raw.beginAt Raw.machine p i = some s)
    (clear : Clear p i) :
    Protected p (Raw.run Raw.machine p b s tape).2 := by
  have src := Sourced.begin init
  have bound := ceiling (b := b) (tape := tape) ok src
  rw [enter init clear] at bound
  have both := Nat.max_le.mp bound
  exact ⟨src.run,safe.mp (Nat.eq_zero_of_le_zero both.1),
    allSaved (Nat.eq_zero_of_le_zero both.2)⟩

#print axioms safe
#print axioms along
#print axioms enter
#print axioms ceiling
#print axioms allSaved
#print axioms execution
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Callback
