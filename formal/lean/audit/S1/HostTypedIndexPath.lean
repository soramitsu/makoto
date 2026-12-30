import HostTypedIndexView

/-! Path-sensitive definedness for the sequence reads in executable
    contracts. Both operands are relevant except for conjunction and
    implication, which open a guard. A read must select an existing
    child. The default outside the sequence cannot witness this rule. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

mutual
def clear : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => true
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Coerce a,_,_⟩ => clear a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩
  | ⟨.Let ⟨_,_,_,none⟩ a b,_,_⟩ => clear a && clear b
  | ⟨.If a b c,_,_⟩ => clear a && clear b && clear c
  | ⟨.Forall [⟨_,_,_,some (lo,hi)⟩] a,_,_⟩ => clear lo && clear hi && clear a
  | ⟨.Call _ args,_,_⟩ => clearArgs args
  | ⟨.Match a [⟨.Some (some ⟨_,_,_,none⟩),b⟩,⟨.None,c⟩],_,_⟩ => clear a && clear b && clear c
  | _ => false
def clearArgs : List Spec → Bool
  | [] => true
  | a::xs => clear a && clearArgs xs
end

def gated (op : SpecBinOp) := decide (op = .And ∨ op = .Implies)

def Selected (p : Schema.Program) (m : Meaning) (v : View) (a b : Spec) (u : Schema.Ty) (s : Span) :=
  let xs := (@mean m p v a).children
  let i := (@mean m p v b).num
  0 ≤ i ∧ i < xs.length ∧ xs[i.toNat]? = some (@mean m p v ⟨.SeqIndex a b,u,s⟩)

inductive Safe (p : Schema.Program) (m : Meaning) : View → Spec → Prop where
  | free {v : View} {e : Spec} (plain : clear e = true) : Safe p m v e
  | old {v : View} {a : Spec} {u : Schema.Ty} {s : Span} (ok : Safe p m {v with cur := v.old} a) : Safe p m v ⟨.Old a,u,s⟩
  | lift {v : View} {a : Spec} {u : Schema.Ty} {s : Span} (ok : Safe p m v a) : Safe p m v ⟨.Lift a,u,s⟩
  | binary {v : View} {a : Spec} {b : Spec} {op : SpecBinOp} {u : Schema.Ty} {s : Span} (left : Safe p m v a)
      (right : (gated op = true → (@mean m p v a).yes) → Safe p m v b) :
      Safe p m v ⟨.Binary op a b,u,s⟩
  | machine {v : View} {a : Spec} {b : Spec} {op : MachineOp} {w : IntTy} {u : Schema.Ty} {s : Span} (left : Safe p m v a) (right : Safe p m v b) :
      Safe p m v ⟨.Machine op w [a,b],u,s⟩
  | read {v : View} {a : Spec} {b : Spec} {u : Schema.Ty} {s : Span} (left : Safe p m v a) (right : Safe p m v b)
      (item : Selected p m v a b u s) : Safe p m v ⟨.SeqIndex a b,u,s⟩
  | call {v : View} {i : Nat} {xs : List Spec} {u : Schema.Ty} {s : Span} (all : ∀ a ∈ xs, Safe p m v a) : Safe p m v ⟨.Call i xs,u,s⟩
  | ranged {v : View} {i : Nat} {name : String} {lo : Spec} {hi : Spec} {a : Spec} {u : Schema.Ty} {s : Span} (start : Safe p m v lo) (stop : Safe p m v hi)
      (loop : ∀ n : Int, (@mean m p v lo).num ≤ n → n < (@mean m p v hi).num →
        Safe p m (v.bind i (.int n)) a) :
      Safe p m v ⟨.Forall [⟨i,name,.MathInt,some (lo,hi)⟩] a,u,s⟩
  | option {v : View} {i : Nat} {name : String} {a b : Spec} {u : Schema.Ty} {s place : Span}
      (actual : v.result = .node .none [] ∨ ∃ n, v.result = .node .some [.int n])
      (someCase : ∀ n : Int, v.result = .node .some [.int n] → Safe p m (v.bind i (.int n)) a)
      (noneCase : v.result = .node .none [] → Safe p m v b) :
      Safe p m v ⟨.Match ⟨.Result,.Option (.Int .Usize),place⟩
        [⟨.Some (some ⟨i,name,.Int .Usize,none⟩),a⟩,⟨.None,b⟩],u,s⟩

theorem selected {ty : Schema.Ty} {sp : Span}
    (lower : 0 ≤ (@mean m p v b).num)
    (upper : (@mean m p v b).num < (@mean m p v a).children.length) :
    Selected p m v a b ty sp := by
  refine ⟨lower,upper,?_⟩
  have pos : (@mean m p v b).num.toNat < (@mean m p v a).children.length := by omega
  rw [mean,nth,if_pos lower,List.getElem?_eq_getElem pos,Option.getD_some]

theorem existsChild {ty : Schema.Ty} {sp : Span} (proof : Safe p m v ⟨.SeqIndex a b,ty,sp⟩) :
    Selected p m v a b ty sp := by
  cases proof with
  | free plain => contradiction
  | read _ _ item => exact item

#print axioms selected
#print axioms existsChild
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
