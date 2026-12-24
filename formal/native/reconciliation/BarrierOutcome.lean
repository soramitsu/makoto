import Barrier
/-! Classification of A32 and T32 results when condition 14 passes.
The theorem permits each response to change the state seen by the next read. -/
namespace NiuePay.Barrier
open Sail
set_option autoImplicit false

variable {σ : Type} (o : Oracle σ)

def Total : Prop := ∀ q s, ∃ t b, o.query q s = .answer t b
def Always (u : Tree) (r : Exit) : Prop := ∀ s, (run o u s).1 = r

variable {o} {a b c d : Tree} {r : Exit}

theorem both (h : Total o) (q : Test) (x : Always o a r) (y : Always o b r) :
    Always o (.two q a b) r := by
  intro s
  obtain ⟨t, v, e⟩ := h q s
  cases v
  · simpa only [run, e] using x t
  · simpa only [run, e] using y t

theorem four (q : Field) (w : Always o a r) (x : Always o b r)
    (y : Always o c r) (z : Always o d r) : Always o (.four q a b c d) r := by
  intro s
  cases h : o.readField q s with
  | mk t i =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with hi | hi | hi | hi <;> subst i
    · simpa only [run,h] using w t
    · simpa only [run,h] using x t
    · simpa only [run,h] using y t
    · simpa only [run,h] using z t

theorem low_exit (x : Always o a r) (y : Always o b r) : Always o (low a b) r := by
  have again := four .el y x y y
  exact four .el x again again again

theorem upgrade_exit (h : Total o) (dom : Domain) (k : Domain → Tree)
    (all : ∀ d, Always o (k d) r) : Always o (upgrade dom k) r := by
  unfold upgrade
  apply low_exit _ (all dom)
  apply both h _ (all dom)
  unfold field
  apply four <;> apply four <;> apply four <;> exact all _

theorem xs_exit (h : Total o) (k : Bool → Tree) (all : ∀ b, Always o (k b) r) :
    Always o (xs true k) r := by
  have last := both h .fnXS (all false) (all true)
  have enabled := both h .hcrxEnabled (all false) last
  have active := both h .using32AtEL2 enabled (all false)
  exact both h .featXS (all false) (low_exit active (all false))

def expected (kind : Kind) (i : Nat) : Exit :=
  if kind = .dsb ∧ (i = 0 ∨ i = 4) then .failed else .returned

theorem arm_exit (h : Total o) (passed : ∀ s, ∃ t, o.query .condition s = .answer t true)
    (kind : Kind) (i : Nat) : Always o (arm kind i) (expected kind i) := by
  intro s
  obtain ⟨t, e⟩ := passed s
  simp only [arm,run,e]
  cases kind with
  | dmb =>
    exact upgrade_exit h _ (fun d => .send .dmb d (parts i).2 false .done)
      (fun _ _ => rfl) t
  | dsb =>
    refine xs_exit h _ ?_ t
    intro x
    by_cases bad : i = 0 ∨ i = 4
    · rcases bad with rfl | rfl <;> exact fun _ => rfl
    · have good : ¬(i / 8 = 0 ∧ i % 4 = 0) := by omega
      simp only [Bool.and_eq_true, beq_iff_eq, good, ↓reduceIte, expected, bad, and_false]
      exact upgrade_exit h _ _ (fun _ _ => rfl)

#print axioms arm_exit
end NiuePay.Barrier
