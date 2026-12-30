import HostTypedForkPostEval

/-! Correctness is uniform in the interpretation of all specification
    functions. The evaluator never chooses a convenient interpretation. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Post
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192


variable [Goal.Meaning] {p : Schema.Program} {f : Func} {v : Goal.View}
    {e : Spec} {z : Scalar} {n : Nat}

theorem sound (ok : eval p f n v e = some z) : z.image = Goal.mean p v e := by
  induction n generalizing v e z with
  | zero => contradiction
  | succ n ih =>
    rw [eval] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,hit,_,_,rfl⟩ := ok
    exact layerSound ih hit

theorem promised {args : List Raw.Full.Value} {t : Store} {x : Raw.Full.Value}
    (ok : clauses p f args t x = true) :
    f.ensures ≠ [] ∧ Goal.Promises p f args t x := by
  simp only [clauses,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun h => by simp [h] at ok,?_⟩
  intro c mem
  exact (sound (ok.2 c mem).2).symm

#print axioms sound
#print axioms promised
end Makoto.S1.Cooperative.Network.Typed.Fork.Post
