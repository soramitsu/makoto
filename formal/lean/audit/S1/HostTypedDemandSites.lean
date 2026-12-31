import HostTypedDemandCore

/-! Collect all directly referenced specification functions including
    those under binders and in call arguments. Unknown forms fail the
    collection. A guarded call requires a separate path proof. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

def join (x y : Option (List Nat)) : Option (List Nat) := do
  return (← x) ++ (← y)

mutual
def sites : Spec → Option (List Nat)
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => some []
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Coerce a,_,_⟩ => sites a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ | ⟨.SeqIndex a b,_,_⟩
  | ⟨.Let ⟨_,_,_,none⟩ a b,_,_⟩ => join (sites a) (sites b)
  | ⟨.If a b c,_,_⟩ | ⟨.Forall [⟨_,_,_,some (a,b)⟩] c,_,_⟩
  | ⟨.Match a [⟨.Some (some ⟨_,_,_,none⟩),b⟩,⟨.None,c⟩],_,_⟩ =>
    join (sites a) (join (sites b) (sites c))
  | ⟨.Call i args,_,_⟩ => join (some [i]) (references args)
  | _ => none
def references : List Spec → Option (List Nat)
  | [] => some []
  | e :: args => join (sites e) (references args)
end

def unconditional (p : Schema.Program) (e : Spec) :=
  (sites e).any fun names => names.all fun i => target p i .free

theorem unrestricted (ok : unconditional p e = true) :
    ∃ names, sites e = some names ∧ ∀ i ∈ names, ∀ ds, Permit p i ds := by
  obtain ⟨names,all,labels⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨names,all,fun i mem _ => openCall (List.all_eq_true.mp labels i mem)⟩

def divisionClause (p : Schema.Program) : Spec → Bool
  | ⟨.Match ⟨.Result,.Option (.Int .I32),_⟩
      [⟨.Some (some ⟨_,_,.Int .I32,none⟩),
       ⟨.Binary .And
         ⟨.Call 0 [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩],.Bool,_⟩
         ⟨.Binary .Eq a ⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩],_,_⟩,_,_⟩,_,_⟩⟩,
       ⟨.None,b⟩],_,_⟩ =>
      target p 0 .free && target p j .divisor && unconditional p a && unconditional p b
  | _ => false

def visitClause (p : Schema.Program) : Spec → Bool
  | ⟨.Binary .Eq a
      ⟨.Call 1 [⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩,⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩],_,_⟩,_,_⟩ =>
      target p 1 .visit && unconditional p a
  | _ => false

inductive Admitted (p : Schema.Program) (m : Meaning) : View → Spec → Prop where
  | all {v : View} {e : Spec} {ids : List Nat}
      (found : sites e = some ids) (every : ∀ i ∈ ids, ∀ ds, Permit p i ds) :
      Admitted p m v e
  | direct {v : View} {i : Nat} {args : List Spec} {ty : Schema.Ty} {sp : Span}
      (plain : references args = some []) (used : Permit p i (@means m p v args)) :
      Admitted p m v ⟨.Call i args,ty,sp⟩
  | binary {v : View} {a b : Spec} {op : SpecBinOp} {ty : Schema.Ty} {sp : Span}
      (left : Admitted p m v a)
      (right : (op = .And → (@mean m p v a).yes) → Admitted p m v b) :
      Admitted p m v ⟨.Binary op a b,ty,sp⟩
  | matched {v : View} {a b : Spec} {i : Nat} {name : String} {ty : Schema.Ty} {sp pos : Span}
      (someCase : ∀ n, Admitted p m (v.bind i (.int n)) a)
      (noneCase : Admitted p m v b) :
      Admitted p m v ⟨.Match ⟨.Result,.Option (.Int .I32),pos⟩
        [⟨.Some (some ⟨i,name,.Int .I32,none⟩),a⟩,⟨.None,b⟩],ty,sp⟩

theorem noGuards (ok : unconditional p e = true) : Admitted p m v e := by
  obtain ⟨ids,found,all⟩ := unrestricted ok
  exact .all found all

theorem permitted {args : List Spec} {ty : Schema.Ty} {sp : Span}
    (ok : Admitted p m v ⟨.Call i args,ty,sp⟩) : Permit p i (@means m p v args) := by
  cases ok with
  | all found every =>
    simp only [sites,join,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
      Option.pure_def] at found
    obtain ⟨_,rfl,_,_,rfl⟩ := found
    exact every i (by simp) _
  | direct _ used => exact used

#print axioms unrestricted
#print axioms permitted
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
