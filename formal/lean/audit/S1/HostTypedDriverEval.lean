import HostTypedDriverCall

/-! Bounded evaluation follows the selected branch only. Both argument
    evaluation and entering another body consume depth, even for calls
    between different declarations or calls inside another call. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def step (p : Schema.Program) (run : Run) (v : View) : Spec → Option Int
  | ⟨.Local i,.MathInt,_⟩ => integer (v.cur i)
  | ⟨.Bound i,.MathInt,_⟩ => integer (v.bound i)
  | ⟨.Int s,.MathInt,_⟩ => s.toInt?
  | ⟨.Neg a,.MathInt,_⟩ => do return -(← run v a)
  | ⟨.Binary op a b,.MathInt,_⟩ => do
    compute (intOp op) (← run v a) (← run v b)
  | ⟨.Let k a b,.MathInt,_⟩ => do
    guard (k.ty = .MathInt)
    run (v.bind k.id (.int (← run v a))) b
  | ⟨.If ⟨.Binary op a b,.Bool,_⟩ yes no,.MathInt,_⟩ => do
    guard (isBool p a.ty = false)
    let bit ← compareInt (intOp op) (← run v a) (← run v b)
    run v (if bit then yes else no)
  | ⟨.Call i es,.MathInt,_⟩ => do
    invoke p run i (← inputs run v es)
  | _ => none

def eval (p : Schema.Program) : Nat → Run
  | 0 => fun _ _ => none
  | n+1 => step p (eval p n)

variable {p : Schema.Program} {M : Meaning}

theorem stepped (eqs : Follows p M) {run : Run} (ih : Faithful p M run) :
    Faithful p M (step p run) := by
  intro v e z ok
  unfold step at ok
  split at ok <;> try contradiction
  · exact obtained ok
  · exact obtained ok
  · rw [mean,ok,Option.getD_some]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,found,rfl⟩ := ok
    rw [mean,ih found,Image.numInt]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,ex,y,ey,hit⟩ := ok
    rw [mean,ih ex,ih ey]
    exact arithmetic hit _
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,x,ex,hit⟩ := ok
    rw [mean,ih ex]
    exact ih hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,sort,x,ex,y,ey,bit,cmp,hit⟩ := ok
    rw [mean,mean,sort,ih ex,ih ey,either]
    cases bit
    · rw [if_neg (mt (tested cmp).mp Bool.false_ne_true)]
      exact ih hit
    · rw [if_pos ((tested cmp).mpr rfl)]
      exact ih hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,args,hit⟩ := ok
    rw [mean,if_neg (show isBool p .MathInt ≠ true from Bool.false_ne_true),supplied ih args]
    exact invoked eqs ih hit

theorem faithful (eqs : Follows p M) (n : Nat) : Faithful p M (eval p n) := by
  induction n with
  | zero => intro _ _ _ ok; contradiction
  | succ _ ih => exact stepped eqs ih

#print axioms stepped
#print axioms faithful
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
