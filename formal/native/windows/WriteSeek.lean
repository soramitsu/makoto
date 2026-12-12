import WriteGraph
import WriteInstructions
import WriteCalls

namespace Windows

private theorem if_success {q : Prop} [Decidable q] {x : Option Result} {r : Result}
    (ok : (if q then x else none) = some r) : q ∧ x = some r := by
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

-- Replay one instruction or one of the two calls that can precede a write.
private theorem seek_step (p : Image) (cfg : Scenario) (s : State) (r : Result)
    (out : List Nat) (calls : Nat)
    (allowed : (match s.pc with
      | .image _ | .api .getStdHandle | .api .exitProcess => true
      | _ => false) = true)
    (ok : step p s = some r) :
    step {p with scenario := cfg} (s.prepend out calls) = some (prependResult out calls r) := by
  have pc : (s.prepend out calls).pc = s.pc := rfl
  cases h : s.pc <;> simp only [h] at allowed <;> try contradiction
  case image va =>
    simp only [step, pc, h, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at ok ⊢
    obtain ⟨u, guard, i, code, t, done, rfl⟩ := ok
    exact ⟨u, guard, i, code, t.prepend out calls,
      execute_prepend p.withoutInput {cfg with input := []} s t i out calls done, rfl⟩
  case api api =>
    have ha : api = .getStdHandle ∨ api = .exitProcess := by
      cases api <;> first | contradiction | simp
    simp only [step, pc, h] at ok ⊢
    rw [stdout_prepend p cfg s out calls api ha, ok]
    rfl

theorem seekWrite_prepend (p : Image) (cfg : Scenario) (s : State) (n : Nat) (r : Result)
    (out : List Nat) (calls : Nat) (o : Observation) (ok : seekWrite p s n = some r)
    (k : match (generalizing := false) r with
      | .inl v => {v with out := out ++ v.out} = o
      | .inr t => Finishes {p with scenario := cfg} (t.prepend out calls) o) :
    Finishes {p with scenario := cfg} (s.prepend out calls) o := by
  induction n generalizing s with
  | zero => simp [seekWrite] at ok
  | succ n ih =>
    unfold seekWrite at ok
    split at ok
    · cases ok
      exact k
    obtain ⟨allowed, ok⟩ := if_success ok
    split at ok
    · rename_i v h
      cases ok
      change {v with out := out ++ v.out} = o at k
      subst o
      exact .exit (seek_step p cfg s _ out calls allowed h)
    · rename_i t h
      exact .next (seek_step p cfg s _ out calls allowed h) (ih t ok)
    · contradiction

end Windows
