import DataCompoundBoolean

/-! Evaluation reads only the selected branch and uses the actual
    arguments in declaration order at each recursive call. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def evaluate (p : Program) : Nat → View → Spec → Option Image
  | 0,_,_ => none
  | n+1,v,e =>
    match e with
    | ⟨.Local i,_,_⟩ => some (v.cur i)
    | ⟨.Int s,_,_⟩ => (s.toInt?).map Image.int
    | ⟨.Bool b,_,_⟩ => some (.bool b)
    | ⟨.Neg a,_,_⟩ => do return .int (-(← evaluate p n v a).num)
    | ⟨.Not a,_,_⟩ => do return .bool (!truth (← evaluate p n v a))
    | ⟨.Binary op a b,_,_⟩ => do compare op (← evaluate p n v a) (← evaluate p n v b)
    | ⟨.If c a b,_,_⟩ => do
      if truth (← evaluate p n v c) then evaluate p n v a else evaluate p n v b
    | ⟨.Call i args,ty,_⟩ => do
      let f ← p.specFns[i]?
      let xs ← args.mapM (evaluate p n v)
      let d ← evaluate p n (.given f xs) f.body
      return if isBool p ty then .bool (truth d) else d
    | _ => none

variable {p : Program} [m : Meaning] {v : View} {i n : Nat} {e : Spec} {d : Image}

theorem parameters
    (step : ∀ v e d, evaluate p n v e = some d → d = mean p v e)
    {args : List Spec} {xs : List Image} (ok : args.mapM (evaluate p n v) = some xs) :
    xs = means p v args := by
  induction args generalizing xs with
  | nil => change some [] = some xs at ok; cases ok; rw [means]
  | cons a rest ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,hd,_,tl,rfl⟩ := ok
    rw [means,step _ _ _ hd,ih tl]

theorem invoke (facts : Follows p m)
    (step : ∀ v e d, evaluate p n v e = some d → d = mean p v e)
    {args : List Spec} {ty : Ty} {s : Span}
    (ok : evaluate p (n+1) v ⟨.Call i args,ty,s⟩ = some d) :
    d = mean p v ⟨.Call i args,ty,s⟩ := by
  simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,index,xs,inputs,r,result,rfl⟩ := ok
  obtain ⟨value,prop⟩ := facts i f xs index
  rw [mean,← parameters step inputs,step _ _ _ result,value,prop,reify]

theorem conditional
    (step : ∀ v e d, evaluate p n v e = some d → d = mean p v e)
    {c a b : Spec} {ty : Ty} {s : Span}
    (ok : evaluate p (n+1) v ⟨.If c a b,ty,s⟩ = some d) :
    d = mean p v ⟨.If c a b,ty,s⟩ := by
  simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,test,ok⟩ := ok
  rw [mean,← step _ _ _ test,either]
  split at ok <;> rename_i h
  · rw [if_pos (trueExactly.mp h)]; exact step _ _ _ ok
  · rw [if_neg (mt trueExactly.mpr h)]; exact step _ _ _ ok

#print axioms parameters
#print axioms invoke
#print axioms conditional
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
