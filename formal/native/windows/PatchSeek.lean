import PatchInstruction
import PatchCall

namespace Windows

private def retryStep (p : Image) (cut : Nat) (s : State) : Bool :=
  match s.pc with
  | .image pc => (p.code pc).any (fun i => i.effects.all (safeEffect p.withoutInput s cut))
  | .api .getStdHandle => safeHandle p s cut
  | _ => false

-- Check every memory operand on the way to the next WriteFile. The
-- epilogue that restores the saved registers is checked separately.
def retry (p : Image) (cut : Nat) (s : State) : Nat → Bool
  | 0 => false
  | n+1 =>
    if s.pc = .api .writeFile then safeCall p s cut
    else retryStep p cut s && match step p s with
      | some (.inr t) => retry p cut t n
      | _ => false

private theorem retry_step (p : Image) (cut value : Nat) (s t : State)
    (allowed : retryStep p cut s = true) (ok : step p s = some (.inr t)) :
    step p (patch cut value s) = some (.inr (patch cut value t)) := by
  have pc : (patch cut value s).pc = s.pc := rfl
  cases h : s.pc <;> simp only [step, pc, h, retryStep] at ok allowed ⊢ <;> try contradiction
  case image va =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, Sum.inr.injEq] at ok ⊢
    obtain ⟨u, guard, i, code, y, done, rfl⟩ := ok
    simp only [code, Option.any_some] at allowed
    refine ⟨u, guard, i, code, _, ?_, rfl⟩
    rw [patch_execute _ _ _ _ _ allowed, done]
    rfl
  case api a =>
    cases a <;> try contradiction
    rw [patch_handle p s cut value allowed, ok]
    rfl

theorem retry_sound (p : Image) (cut value : Nat) (s : State) (n : Nat)
    (safe : retry p cut s n = true) :
    ∃ t, seekWrite p s n = some (.inr t) ∧
         seekWrite p (patch cut value s) n = some (.inr (patch cut value t)) ∧
         safeCall p t cut = true := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    have pc : (patch cut value s).pc = s.pc := rfl
    unfold retry at safe
    split at safe
    · rename_i target
      exact ⟨s, by rw [seekWrite, if_pos target], by rw [seekWrite, pc, if_pos target], safe⟩
    · rename_i other
      rw [Bool.and_eq_true] at safe
      obtain ⟨allowed, remain⟩ := safe
      split at remain
      · rename_i t next
        have same := retry_step p cut value _ _ allowed next
        simp only [seekWrite, pc, if_neg other, next, same]
        cases h : s.pc <;> simp only [retryStep, h] at allowed <;> try contradiction
        case api a => cases a <;> first | contradiction | exact ih t remain
        exact ih t remain
      · contradiction

end Windows
