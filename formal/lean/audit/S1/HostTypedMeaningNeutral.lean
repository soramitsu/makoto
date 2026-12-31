import HostTypedMeaningWindows

/-! Clauses without calls to specification functions. Result and old
    refer to the original contract view. Coercions of locals and results
    are compared only in the existing Core mean, which uses its default
    image there. This is not a validation of refinement coercion. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def neutral : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => true
  | ⟨.Coerce ⟨.Local _,_,_⟩,_,_⟩ | ⟨.Coerce ⟨.Result,_,_⟩,_,_⟩ => true
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => neutral a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ =>
    neutral a && neutral b
  | ⟨.If a b c,_,_⟩ => neutral a && neutral b && neutral c
  | ⟨.Forall [⟨_,_,_,some (lo,hi)⟩] a,_,_⟩ => neutral lo && neutral hi && neutral a
  | _ => false

theorem constant (p : Schema.Program) (m n : Meaning) (e : Spec)
    (ok : neutral e = true) (v : View) : @mean m p v e = @mean n p v e := by
  induction e using neutral.induct generalizing v <;>
    simp only [neutral,Bool.and_eq_true] at ok <;> try contradiction
  all_goals first
    | rfl
    | (rename_i ih; simp only [mean,ih ok])
    | (rename_i ia ib; simp only [mean,ia ok.1,ib ok.2])
    | (rename_i ia ib ic; simp only [mean,spread,ia ok.1.1,ib ok.1.2,ic ok.2])

#print axioms constant
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
