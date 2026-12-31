import HostProjectedDutyExpression

/-! The ordinary renderer omits vector views. For a nested
    row length test, issue a distinct inside obligation at each
    selector, in the order in which its elements are read. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

variable {xs ys : Rows.Steps} {value : Goal.Image}

def Covered (p : Schema.Program) (v : Goal.View) : Rows.Steps → Goal.Image → Prop
  | [],_ => True
  | (i,ty)::xs,a => 0 ≤ (v.cur i).num ∧ (v.cur i).num < (a.children.length : Int) ∧
    Covered p v xs (Goal.nth (Goal.default p ty) a.children (v.cur i).num)

theorem portions (ok : Covered p v (xs ++ ys) value) :
    Covered p v xs value ∧ Covered p v ys (Rows.walk p v.cur xs value) := by
  induction xs generalizing value with
  | nil => exact ⟨True.intro,ok⟩
  | cons a _ ih =>
    obtain ⟨i,t⟩ := a
    obtain ⟨lo,hi,next⟩ := ok
    obtain ⟨l,r⟩ := ih next
    exact ⟨⟨lo,hi,l⟩,r⟩

def route (E : Goal.Env) (S : Goal.Scope) : Rows.Steps → Goal.Term → Option (List Goal.Duty)
  | [],_ => some []
  | (i,ty)::xs,u => do
    let k ← (E.cur[i]?).join
    return S.owe (k.inside u) ++ (← route E S xs (.get ty u k))

variable [Goal.Meaning]

theorem guarded (shown : Goal.Shows p ρ E v) (ok : route E S xs term = some ds)
    (holds : Satisfied p ρ ds) (ready : Ready p ρ S) : Covered p v xs (term.val p ρ) := by
  induction xs generalizing ds term with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨i,ty⟩ := a
    simp only [route,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨key,hit,rest,more,rfl⟩ := ok
    obtain ⟨now,later⟩ := splitDuties holds
    have same := Edge.reads shown hit
    have bounds := owed ready now
    simp only [Goal.Term.inside,Goal.Term.and,Goal.Term.le,Goal.Term.lt,Goal.Term.holdsAnd,
      Goal.Term.holdsLe,Goal.Term.holdsLt,Goal.Term.valLen,Goal.Term.valInt,
      Goal.Image.numInt,same] at bounds
    refine ⟨bounds.1,bounds.2,?_⟩
    simpa only [Goal.Term.valGet,same] using ih more later

theorem scalar (read : Ranges.narrow e = some i) : Safe p v e := by
  unfold Ranges.narrow at read
  split at read <;> try contradiction
  all_goals simp [Safe]

theorem safeRow (ok : Rows.chain e = some (i,xs)) (holds : Covered p v xs (v.cur i)) :
    Safe p v e := by
  fun_induction Rows.chain e generalizing i xs
  case case1 => exact True.intro
  case case2 ih => exact ih ok holds
  case case3 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,earlier,_,key,rfl,rfl⟩ := ok
    obtain ⟨base,last⟩ := portions holds
    rw [Safe,Rows.path earlier,Ranges.scalar key]
    exact ⟨ih earlier base,scalar key,last.1,last.2.1⟩
  case case4 => contradiction

#print axioms portions
#print axioms guarded
#print axioms scalar
#print axioms safeRow
end Makoto.S1.HostReserve.Projected.Duty
