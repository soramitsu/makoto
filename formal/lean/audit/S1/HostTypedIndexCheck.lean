import HostTypedIndexWitness

/-! Check source paths. Static facts are independent of newly opened
    binders, and local facts are carried only in their active branch. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

abbrev Test := Names → List Fact → Spec → Bool

def walk (p : Schema.Program) (r : Table) (f : Func) (post : Bool) (g : List Fact)
    (child : Test) (σ : Names) (h : List Fact) : Spec → Bool
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ => child σ h a
  | ⟨.Binary op a b,_,_⟩ =>
    child σ h a && child σ (if gated op then infer p r f post 16 σ a ++ h else h) b
  | ⟨.Machine _ _ [a,b],_,_⟩ => child σ h a && child σ h b
  | ⟨.SeqIndex a b,_,_⟩ =>
    child σ h a && child σ h b && access p r f post σ (g ++ h) a b
  | ⟨.Call _ xs,_,_⟩ => xs.all (child σ h)
  | ⟨.Forall [⟨i,_,.MathInt,some (lo,hi)⟩] a,_,_⟩ =>
    match number p r f post emptyNames lo,number p r f post emptyNames hi with
    | some x,some y =>
      child σ h lo && child σ h hi && child (assign emptyNames i (.var i)) (interval i x y) a
    | _,_ => false
  | ⟨.Match ⟨.Result,.Option (.Int .Usize),_⟩
      [⟨.Some (some ⟨i,_,.Int .Usize,none⟩),a⟩,⟨.None,b⟩],_,_⟩ =>
    post && decide (f.ret = .Option (.Int .Usize)) &&
      child (assign emptyNames i (.var i)) [.le (.lit 0) (.var i)] a && child σ h b
  | _ => false

def inspect (p : Schema.Program) (r : Table) (f : Func) (post : Bool)
    (g : List Fact) : Nat → Test
  | 0 => fun _ _ _ => false
  | n+1 => fun σ h e => clear e || walk p r f post g (inspect p r f post g n) σ h e

def Protects (p : Schema.Program) (r : Table) (f : Func) (post : Bool)
    (g : List Fact) (child : Test) :=
  ∀ {σ q v h e}, Context p f post σ q v → Persistent q g → Valid q h →
    child σ h e = true → Safe p (interpretation p r) v e

theorem walked {child : Test} (defs : accepts p r = true) (ih : Protects p r f post g child)
    (ok : Context p f post σ q v) (base : Persistent q g) (localFacts : Valid q h)
    (hit : walk p r f post g child σ h e = true) : Safe p (interpretation p r) v e := by
  unfold walk at hit
  split at hit <;> try contradiction
  all_goals try simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  · exact .old (ih (snapshot ok) base localFacts hit)
  · exact .lift (ih ok base localFacts hit)
  · refine .binary (ih ok base localFacts hit.1) fun guard => ?_
    apply ih ok base _ hit.2
    split
    · rename_i active
      exact combine (inferred defs ok (guard active)) localFacts
    exact localFacts
  · exact .machine (ih ok base localFacts hit.1) (ih ok base localFacts hit.2)
  · exact .read (ih ok base localFacts hit.1.1) (ih ok base localFacts hit.1.2)
      (witnessed defs ok (combine (current base) localFacts) hit.2)
  · exact .call fun _ mem => ih ok base localFacts (List.all_eq_true.mp hit _ mem)
  · split at hit <;> try contradiction
    rename_i lo hi
    simp only [Bool.and_eq_true] at hit
    exact .ranged (ih ok base localFacts hit.1.1) (ih ok base localFacts hit.1.2)
      (fun n low high => ih (quantify ok _ n) (fresh base _ n) (ranged defs ok lo hi low high) hit.2)
  exact .option (actualOption (i:=0) ok hit.1.1.1 hit.1.1.2).1
    (fun n some => ih (quantify ok _ n) (fresh base _ n)
      ((actualOption ok hit.1.1.1 hit.1.1.2).2 n some) hit.1.2)
    (fun _ => ih ok base localFacts hit.2)

theorem guardedPaths (defs : accepts p r = true) :
    Protects p r f post g (inspect p r f post g i) := by
  induction i with
  | zero => intro _ _ _ _ _ _ _ _ hit; contradiction
  | succ _ ih =>
    intro _ _ _ _ _ ok base facts hit
    rcases Bool.or_eq_true_iff.mp hit with yes|use
    · exact .free yes
    exact walked defs ih ok base facts use

#print axioms guardedPaths
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
