import HostFlowDynamicPushAtoms

/-! A leaf can constrain the complete contents, their length, or both.
    Comparisons read the actual elements after all writes and moves.
    The comparison does not inspect the allocation name or capacity. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def comparedLength (z n : Int) : SpecBinOp → Option Bool
  | .Eq => some (decide (z = n))
  | .Ne => some (decide (z ≠ n))
  | .Le => some (decide (z ≤ n))
  | .Lt => some (decide (z < n))
  | .Ge => some (decide (z ≥ n))
  | .Gt => some (decide (z > n))
  | _ => none

def leaf (f : Func) (args : List Full.Value) (t : Schema.Ty) (xs : List Full.Value) :
    Schema.Spec → Option Bool
  | ⟨.Binary .Eq ⟨.View ⟨.Result,.Vec a,_⟩,.Seq b,_⟩ rhs,.Bool,_⟩ => do
    guard (a = t ∧ b = t)
    let ys ← sequence f args t rhs
    return decide (xs = ys)
  | ⟨.Binary op ⟨.SeqLen ⟨.View ⟨.Result,.Vec a,_⟩,.Seq b,_⟩,.MathInt,_⟩
      ⟨.Int text,.MathInt,_⟩,.Bool,_⟩ => do
    guard (a = t ∧ b = t)
    let n ← text.toInt?
    comparedLength xs.length n op
  | _ => none

variable {z n : Int} {op : SpecBinOp} [Meaning] {p : Schema.Program}
  {f : Func} {args xs : List Full.Value} {t : Schema.Ty} {s : Schema.Spec}

omit [Meaning] in
theorem lengthTrue (ok : comparedLength z n op = some true) :
    (meanBinary op false (.int z) (.int n)).yes := by
  unfold comparedLength at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.some.injEq,decide_eq_true_eq] at ok
  all_goals simp [meanBinary,judgedYes,compared,intOp,Image.int,Image.num,ok]

theorem leafTrue (id : Option Nat) (cap : Nat) (ok : leaf f args t xs s = some true) :
    (mean p (original args (.node (.vec id cap) xs)) s).yes := by
  unfold leaf at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,decide_eq_true_eq] at ok
  · obtain ⟨_,_,_,got,rfl⟩ := ok
    rw [mean,mean,mean,ordered _ got]
    simp only [original,image,Goal.label,Option.getD_some,meanBinary,judgedYes]
    have seq (u : Schema.Ty) : isBool p (.Seq u) = false := rfl
    rw [seq,if_neg (by decide)]
    trivial
  obtain ⟨_,_,_,read,hit⟩ := ok
  have math : isBool p .MathInt = false := rfl
  simp only [mean,original,math,read,image,Goal.label,Option.getD_some,Image.children,List.length_map]
  exact lengthTrue hit

#print axioms leafTrue
end Makoto.S1.HostReserve.VC.PushAudit
