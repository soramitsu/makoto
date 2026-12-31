import HostTypedIndexTerms

/-! Extract conservative inequalities from guard and contract truth.
    A disjunction yields only the disjunctive bound valid in both arms.
    Let aliases follow actual binder identifiers. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

def comparison (op : Expr → Expr → Fact) (s t : Option Expr) : List Fact :=
  match s,t with | some a,some b => [op a b] | _,_ => []

theorem compareValid {op : Expr → Expr → Fact}
    (ok : ∀ s t, number p r f post σ a = some s → number p r f post σ b = some t →
      Holds q (op s t)) :
    Valid q (comparison op (number p r f post σ a) (number p r f post σ b)) := by
  unfold comparison
  split
  · exact single (ok _ _ (by assumption) (by assumption))
  exact vacuous

def alternative (g h : List Fact) : List Fact :=
  match g,h with
  | .eq x y :: _, .le w z :: _ => if x = w then [.limit x y z] else []
  | _,_ => []

theorem eitherBound (law : Valid q g ∨ Valid q h) : Valid q (alternative g h) := by
  unfold alternative
  split <;> try exact vacuous
  split <;> try exact vacuous
  rename_i same
  subst same
  apply single
  rcases law with a|a
  · exact Or.inl (a _ List.mem_cons_self)
  exact Or.inr (a _ List.mem_cons_self)

def layer (p : Schema.Program) (r : Table) (f : Func) (post : Bool)
    (child : Names → Spec → List Fact) (σ : Names) : Spec → List Fact
  | ⟨.Binary .Lt a b,_,_⟩ =>
    comparison .lt (number p r f post σ a) (number p r f post σ b)
  | ⟨.Binary .Le a b,_,_⟩ =>
    comparison .le (number p r f post σ a) (number p r f post σ b)
  | ⟨.Binary .Gt a b,_,_⟩ =>
    comparison .lt (number p r f post σ b) (number p r f post σ a)
  | ⟨.Binary .Eq a b,_,_⟩ =>
    if isBool p a.ty then [] else comparison .eq (number p r f post σ a) (number p r f post σ b)
  | ⟨.Binary .And a b,_,_⟩ => child σ a ++ child σ b
  | ⟨.Binary .Or a b,_,_⟩ => alternative (child σ a) (child σ b)
  | ⟨.Let z a b,_,_⟩ =>
    match number p r f post σ a with
    | some t => child (assign σ z.id t) b
    | none => []
  | _ => []

def infer (p : Schema.Program) (r : Table) (f : Func) (post : Bool) :
    Nat → Names → Spec → List Fact
  | 0 => fun _ _ => []
  | n+1 => layer p r f post (infer p r f post n)

theorem inferred (defs : accepts p r = true) (ok : Context p f post σ q v)
    (yes : (@mean (interpretation p r) p v e).yes) :
    Valid q (infer p r f post i σ e) := by
  letI : Meaning := interpretation p r
  induction i generalizing σ v e with
  | zero => exact vacuous
  | succ i ih =>
    rw [infer,layer.eq_def]
    split <;> try exact vacuous
    all_goals try rw [mean,meanBinary,judgedYes] at yes
    · apply compareValid
      intro s t x y
      rw [Holds,← exactNumber defs ok x,← exactNumber defs ok y]
      exact yes
    · apply compareValid
      intro s t x y
      rw [Holds,← exactNumber defs ok x,← exactNumber defs ok y]
      exact yes
    · apply compareValid
      intro s t x y
      rw [Holds,← exactNumber defs ok x,← exactNumber defs ok y]
      exact yes
    · split <;> try exact vacuous
      rename_i no
      rw [if_neg no] at yes
      apply compareValid
      intro s t x y
      rw [Holds,← exactNumber defs ok x,← exactNumber defs ok y,yes]
    · exact combine (ih ok yes.1) (ih ok yes.2)
    · exact eitherBound (yes.imp (ih ok) (ih ok))
    split <;> try exact vacuous
    rename_i found
    rw [mean] at yes
    exact ih (bind ok (exactNumber defs ok found)) yes

#print axioms eitherBound
#print axioms inferred
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
