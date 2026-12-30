import HostTypedGuardedCall

/-! Use a summary only on a strictly earlier call in the checked
    group order. Derive its domain from the symbolic operands. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def layer (p : Schema.Program) (t : Table) (n : Nat) (rs : Rows) (env : Vars) (work : Spec → Option Form) :
    Spec → Option Form
  | ⟨.Local i,.MathInt,_⟩ => env i
  | ⟨.Int s,.MathInt,_⟩ => s.toInt?.map Form.constant
  | ⟨.Neg a,.MathInt,_⟩ => do return Form.scale (-1) (← work a)
  | ⟨.Binary op a b,.MathInt,_⟩ => do Form.arithmetic op (← work a) (← work b)
  | ⟨.If ⟨.Binary op a b,.Bool,_⟩ yes no,.MathInt,_⟩ => do
    let bit ← Form.test op (← work a) (← work b)
    work (if bit then yes else no)
  | ⟨.Call j es,.MathInt,_⟩ => do invoke p t n rs j (← arguments work es)
  | _ => none

def summarize (p : Schema.Program) (t : Table) (n : Nat) (rs : Rows) (env : Vars) : Nat → Spec → Option Form
  | 0 => fun _ => none
  | d+1 => layer p t n rs env (summarize p t n rs env d)

variable {rs : Rows} {p : Schema.Program} {t : Table} {M : Meaning} {xs : List Int} {env : Vars}
    {i : Nat} {ys : List Image} {u : Groups.Scheme} {v : View}

theorem layered {n : Nat} (d : Domain xs) (facts : Holds xs rs) (prior : Prior p t M u i ys) (envOK : Matches xs env v)
    {work : Spec → Option Form} (ih : Preserves p u M i ys xs v work) :
    Preserves p u M i ys xs v (layer p t n rs env work) := by
  intro s e f scope visit ok
  unfold layer at ok
  split at ok <;> try contradiction
  · exact envOK ok
  · obtain ⟨n,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [mean,hit,Option.getD_some,Form.runConst]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,hit,rfl⟩ := ok
    simp only [Groups.visit] at visit
    rw [mean,ih scope visit hit,Image.numInt,Form.runScale,Int.neg_one_mul]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,hit⟩ := ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp visit
    rw [mean,ih scope l ha,ih scope r hb]
    exact Form.calculated hit xs _
  · rename_i op left right sp yes no _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,bit,sel,hit⟩ := ok
    simp only [Groups.visit,Bool.and_eq_true] at visit
    obtain ⟨⟨⟨l,r⟩,thenArm⟩,elseArm⟩ := visit
    have test : (@mean M p v ⟨.Binary op left right,.Bool,sp⟩).yes ↔ bit = true := by
      rw [mean,ih scope l ha,ih scope r hb]
      exact Form.tested d sel _
    rw [mean,either]
    cases bit
    · rw [if_neg (mt test.mp Bool.false_ne_true)]
      exact ih (scope.branch test) elseArm hit
    · rw [if_pos (test.mpr rfl)]
      exact ih (scope.branch test) thenArm hit
  · obtain ⟨args,values,hit⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨scan,edge⟩ := Bool.and_eq_true_iff.mp visit
    rw [mean,if_neg (show isBool p .MathInt ≠ true from Bool.false_ne_true)]
    exact earlier facts prior scope edge (collected ih scope scan values) hit

theorem summarized {n : Nat} (d : Domain xs) (facts : Holds xs rs) (prior : Prior p t M u i ys) (envOK : Matches xs env v)
    (depth : Nat) : Preserves p u M i ys xs v (summarize p t n rs env depth) := by
  induction depth with
  | zero => intro _ _ _ _ _ bad; contradiction
  | succ _ ih => exact layered d facts prior envOK ih

#print axioms layered
#print axioms summarized
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
