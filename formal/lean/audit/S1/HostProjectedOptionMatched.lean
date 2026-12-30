import HostProjectedOptionSelected

/-! A selected postcondition witnesses the actual match arm,
    its truth and the operations reached there. No assumption of
    a particular option result or guessed payload is required. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}
    {σ : Goal.Sym} {z : Int} {w : IntTy} {name : String} {pos : Schema.Span}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {a : Goal.Term}
    {v : Full.Value} {t : Store} {args : List Full.Value}

def inspect (p : Schema.Program) (f : Func) (σ : Goal.Sym)
    (entry : List (Option Goal.Term)) (a : Goal.Term) : Spec → Bool
  | ⟨.Match ⟨.Result,.Option (.Int w),_⟩
      [⟨.Some (some ⟨i,_,.Int k,none⟩),x⟩,⟨.None,y⟩],.Bool,_⟩ =>
    decide (f.ret = .Option (.Int w) ∧ k = w) && Ensure.fresh σ entry (some a) &&
      path p f ((Goal.Env.mk σ.cur entry (some a) []).bind i (σ.scope.next (.Int w))) x &&
      absent p f σ entry a y
  | _ => false

variable [m : Goal.Meaning]

inductive Selected (p : Schema.Program) (u : Goal.View) : Spec → Prop where
  | found {w : IntTy} {i : Nat} {name : String} {x y : Spec} {pos sp : Schema.Span} {z : Int}
      (actual : u.result = .node .some [.int z]) (range : Data.inRange w z = true)
      (safe : Checked p (u.bind i (.int z)) x) (holds : (Goal.mean p (u.bind i (.int z)) x).yes) :
      Selected p u (expr w i name x y pos sp)
  | missing {w : IntTy} {i : Nat} {name : String} {x y : Spec} {pos sp : Schema.Span}
      (actual : u.result = .node .none []) (safe : Ensure.Reads p u y ∨ Checked p u y)
      (holds : (Goal.mean p u y).yes) : Selected p u (expr w i name x y pos sp)

theorem matched (law : Goal.Follows p m) (source : Inputs f u)
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,some a,[]⟩ u) (base : Ensure.Ready p ρ σ)
    (typed : Rep p f.ret u.result)
    (hit : inspect p f σ entry a e = true)
    (made : Goal.defined p ⟨σ.cur,entry,some a,[]⟩ σ.scope e = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) (holds : (Goal.mean p u e).yes) :
    Selected p u e := by
  unfold inspect at hit
  split at hit <;> try contradiction
  rename_i w pos i name k x y sp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨ret,rfl⟩,fresh⟩,someCase⟩,noneCase⟩ := hit
  change Goal.defined p _ _ (expr _ i name x y pos sp) = some ds at made
  change (Goal.mean p u (expr _ i name x y pos sp)).yes at holds
  obtain ⟨term,ws,first,second,eq,wf,left,right,rfl⟩ := issued made
  change some a = some term at eq
  cases eq
  rw [Goal.Sym.duties,List.map_append] at paid
  rw [ret] at typed
  rcases optionValue typed with none'|⟨z,some',valid⟩
  · refine .missing none' (emptyArm law source shown base none' noneCase right
      (fun _ mem => paid _ (List.mem_append_right _ mem))) ?_
    rwa [falseBranch none'] at holds
  refine .found some' valid (presentArm law source shown base fresh some' valid wf someCase left
    (fun _ mem => paid _ (List.mem_append_left _ mem))) ?_
  rwa [trueBranch some'] at holds

#print axioms matched
end Makoto.S1.HostReserve.Projected.OptionCases
