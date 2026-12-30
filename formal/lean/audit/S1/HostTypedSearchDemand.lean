import HostTypedGuardedStep

/-! Generate demands while following the symbolic branch. A proposed
    summary may predict an expression, but the original evaluator can
    use the prediction only after every collected guard is justified. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

abbrev Visit := Spec → Option (Form × Rows)

def args (work : Visit) : List Spec → Option (Rows × Rows)
  | [] => some ([],[])
  | e::es => do
    let (f,qs) ← work e
    let (fs,more) ← args work es
    return (f::fs,qs ++ more)

def node (p : Schema.Program) (t : Table) (d : Nat) (env : Vars) (work : Visit) : Visit
  | ⟨.Local i,.MathInt,_⟩ => do return (← env i,[])
  | ⟨.Int s,.MathInt,_⟩ => do return (Form.constant (← s.toInt?),[])
  | ⟨.Neg a,.MathInt,_⟩ => do
    let (f,qs) ← work a
    return (Form.scale (-1) f,qs)
  | ⟨.Binary op a b,.MathInt,_⟩ => do
    let (f,qs) ← work a
    let (g,more) ← work b
    return (← Form.arithmetic op f g,qs ++ more)
  | ⟨.If ⟨.Binary op a b,.Bool,_⟩ yes no,.MathInt,_⟩ => do
    let (f,qs) ← work a
    let (g,more) ← work b
    let bit ← Form.test op f g
    let (h,rest) ← work (if bit then yes else no)
    return (h,qs ++ more ++ rest)
  | ⟨.Call i es,.MathInt,_⟩ => do
    let (fs,qs) ← args work es
    let g ← p.specFns[i]?
    let f ← t[i]?
    guard (signature g fs.length)
    let more ← requirements d g fs
    return (f.apply fs,qs ++ more)
  | _ => none

def demands (p : Schema.Program) (t : Table) (d : Nat) (env : Vars) : Nat → Visit
  | 0 => fun _ => none
  | k+1 => node p t d env (demands p t d env k)

def Aligns (rs : Rows) (work : Visit) (actual : Spec → Option Form) :=
  ∀ {e f qs}, work e = some (f,qs) → implies rs qs = true → actual e = some f

variable {p : Schema.Program} {t : Table} {d : Nat} {rs qs ts : Rows} {env : Vars}
    {work : Visit} {actual : Spec → Option Form}

theorem joined : implies rs (qs ++ ts) = true ↔ implies rs qs = true ∧ implies rs ts = true := by
  simp [implies]

theorem gathered {es : List Spec} {fs : Rows} (ih : Aligns rs work actual)
    (pass : args work es = some (fs,qs)) (met : implies rs qs = true) :
    arguments actual es = some fs := by
  induction es generalizing fs qs with
  | nil => cases pass; rfl
  | cons e es next =>
    simp only [args,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at pass
    obtain ⟨f,q,hit,tail,more,rest,rfl,rfl⟩ := pass
    obtain ⟨a,b⟩ := joined.mp met
    simp [arguments,ih hit a,next rest b]

theorem traced (ih : Aligns rs work actual) :
    Aligns rs (node p t d env work) (Guarded.layer p t d rs env actual) := by
  intro e f goals pass met
  unfold node at pass
  split at pass <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Static.guarded,Option.some.injEq,Prod.mk.injEq] at pass
  · obtain ⟨_,hit,rfl,rfl⟩ := pass
    exact hit
  · obtain ⟨_,hit,rfl,rfl⟩ := pass
    simp [Guarded.layer,hit]
  · obtain ⟨a,q,hit,rfl,rfl⟩ := pass
    simp [Guarded.layer,ih hit met]
  · obtain ⟨a,q,hit,b,more,second,_,op,rfl,rfl⟩ := pass
    obtain ⟨l,r⟩ := joined.mp met
    simp [Guarded.layer,ih hit l,ih second r,op]
  · obtain ⟨a,q,hit,b,more,second,bit,cmp,h,rest,taken,rfl,rfl⟩ := pass
    obtain ⟨l,u⟩ := joined.mp met
    obtain ⟨l,r⟩ := joined.mp l
    simp [Guarded.layer,ih hit l,ih second r,cmp,ih taken u]
  obtain ⟨fs,q,hit,g,idx,a,row,_,sig,more,obligations,rfl,rfl⟩ := pass
  obtain ⟨l,r⟩ := joined.mp met
  simp [Guarded.layer,gathered ih hit l,invoke,idx,row,sig,obligations,r]
  rfl

theorem aligned (k : Nat) :
    Aligns rs (demands p t d env k) (summarize p t d rs env k) := by
  induction k with
  | zero => intro _ _ _ bad; contradiction
  | succ k ih => exact traced ih

#print axioms joined
#print axioms gathered
#print axioms traced
#print axioms aligned
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
