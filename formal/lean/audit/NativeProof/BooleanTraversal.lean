import audit.NativeProof.StructuralIntern

namespace NativeProof.BooleanTraversal

open ScalarConstruction ScalarNodes StructuralIntern

inductive Connective where
  | gate (k : ScalarSource.Bin)
  | implies

inductive Expr where
  | literal (b : Bool)
  | atom (i : Nat)
  | neg (p : Expr)
  | join (k : Connective) (p q : Expr)

abbrev Expr.binary (k : ScalarSource.Bin) (p q : Expr) := Expr.join (.gate k) p q
abbrev Expr.imp (p q : Expr) := Expr.join .implies p q

def connectiveValue : Connective → Bool → Bool → Bool
  | .gate k, a, b => truth k a b
  | .implies, a, b => !a || b

def eval (inputs : Nat → Bool) : Expr → Bool
  | .literal b => b
  | .atom i => inputs i
  | .neg p => !eval inputs p
  | .join k p q => connectiveValue k (eval inputs p) (eval inputs q)

/-- Both children have already been visited when Rust dispatches the operator.
Implication inserts the negation into that arena before the final disjunction. -/
def finish [DecidableEq A] (k : Connective) (s : Arena A) (i j : Nat) : Arena A × Nat :=
  match k with
  | .gate op => insert s (.binary op i j)
  | .implies =>
      let (withNeg, ni) := StructuralIntern.insert s (.neg i)
      insert withNeg (.binary .disj ni j)

/-- Input leaves refer to results of earlier lowering, such as a comparison
or a Boolean variable. Fix their scope before visiting either child. -/
def visit [DecidableEq A] (inputCount : Nat) (s : Arena A) : Expr → Option (Arena A × Nat)
  | .literal b => some (insert s (.literal b))
  | .atom i => if i < inputCount then some (s, i) else none
  | .neg p => do
      let (s₁, i) ← visit inputCount s p
      return insert s₁ (.neg i)
  | .join k p q => do
      let (s₁, i) ← visit inputCount s p
      let (s₂, j) ← visit inputCount s₁ q
      return finish k s₂ i j

def lower [DecidableEq A] (s : Arena A) (t : Expr) : Option (Arena A × Nat) :=
  visit s.nodes.length s t

def inScope (inputs : Nat) : Expr → Prop
  | .literal _ => True
  | .atom i => i < inputs
  | .neg p => inScope inputs p
  | .join _ p q => inScope inputs p ∧ inScope inputs q

private theorem visit_succeeds_iff [DecidableEq A] (inputs : Nat) (s : Arena A) (t : Expr) :
    (visit inputs s t).isSome = true ↔ inScope inputs t := by
  induction t generalizing s with
  | literal b => simp [visit,inScope]
  | atom i => by_cases bound : i < inputs <;> simp [visit,inScope,bound]
  | neg p ih =>
    cases left : visit inputs s p with
    | none => simpa [visit,left,inScope] using ih s
    | some child => obtain ⟨s₁,i⟩ := child; simpa [visit,left,inScope] using ih s
  | join k p q leftIH rightIH =>
    cases left : visit inputs s p with
    | none =>
      have outside : ¬ inScope inputs p := by simpa [left] using leftIH s
      simp [visit,left,inScope,outside]
    | some child =>
      obtain ⟨s₁,i⟩ := child
      have inside : inScope inputs p := by simpa [left] using leftIH s
      cases right : visit inputs s₁ q with
      | none => simpa [visit,left,right,inScope,inside] using rightIH s₁
      | some child =>
        obtain ⟨s₂,j⟩ := child
        simpa [visit,left,right,inScope,inside] using rightIH s₁

/-- A well-scoped expression always builds. Intermediate allocations cannot
bring a previously out-of-scope leaf into scope. -/
theorem lower_succeeds_iff [DecidableEq A] (s : Arena A) (t : Expr) :
    (lower s t).isSome = true ↔ inScope s.nodes.length t :=
  visit_succeeds_iff _ s t

private theorem compose (a : Extends m₀ m₁ n₀ n₁) (b : Extends m₁ m₂ n₁ n₂) :
    Extends m₀ m₂ n₀ n₂ :=
  ⟨Nat.le_trans a.size b.size, fun i h => (b.old i (Nat.lt_of_lt_of_le h a.size)).trans (a.old i h)⟩

private theorem finish_sound [DecidableEq A] (k : Connective) (s : Arena A) (i j : Nat)
    (atom : A → Bool) (m : Nat → Bool) (wf : WellFormed s) (good : Good atom m s.nodes)
    (left : i < s.nodes.length) (right : j < s.nodes.length) :
    WellFormed (finish k s i j).1 ∧ ∃ next, Good atom next (finish k s i j).1.nodes ∧
      Extends m next s.nodes.length (finish k s i j).1.nodes.length ∧
      (finish k s i j).2 < (finish k s i j).1.nodes.length ∧
      next (finish k s i j).2 = connectiveValue k (m i) (m j) := by
  cases k with
  | gate op =>
    have safe : InRange s.nodes (.binary op i j) := by simpa [InRange,refs] using And.intro left right
    exact ⟨(insert_add s wf _ safe).2.1,insert_meaning s wf _ safe atom m good⟩
  | implies =>
    have safe : InRange s.nodes (.neg i) := by simpa [InRange,refs] using left
    let pair := StructuralIntern.insert s (.neg i)
    have wf₁ : WellFormed pair.1 := (insert_add s wf _ safe).2.1
    obtain ⟨m₁,v₁,e₁,hi,x⟩ := insert_meaning s wf _ safe atom m good
    have both : InRange pair.1.nodes (.binary .disj pair.2 j) := by
      simpa [InRange,refs] using And.intro hi (Nat.lt_of_lt_of_le right e₁.size)
    obtain ⟨m₂,v₂,e₂,root,y⟩ := insert_meaning pair.1 wf₁ _ both atom m₁ v₁
    refine ⟨(insert_add pair.1 wf₁ _ both).2.1,m₂,v₂,compose e₁ e₂,root,?_⟩
    change m₂ (insert pair.1 (.binary .disj pair.2 j)).2 = (!m i || m j)
    have negValue : m₁ pair.2 = !m i := x
    simpa [meaning,truth,negValue,e₁.old j right] using y

private theorem visit_sound [DecidableEq A] (t : Expr) (inputs : Nat) (seed : Nat → Bool)
    (atom : A → Bool) (s out : Arena A) (i : Nat) (old : Nat → Bool)
    (wf : WellFormed s) (valid : Good atom old s.nodes) (bound : inputs ≤ s.nodes.length)
    (agree : ∀ j, j < inputs → old j = seed j) (done : visit inputs s t = some (out,i)) :
    WellFormed out ∧ ∃ next, Good atom next out.nodes ∧
      Extends old next s.nodes.length out.nodes.length ∧ i < out.nodes.length ∧ next i = eval seed t := by
  induction t generalizing s out i old with
  | literal b =>
    simp only [visit, Option.some.injEq] at done
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp done.symm
    have safe : InRange s.nodes (.literal b) := by simp [InRange,refs]
    exact ⟨(insert_add s wf _ safe).2.1, insert_meaning s wf _ safe atom old valid⟩
  | atom j =>
    simp only [visit] at done
    split at done
    next ready =>
      cases done
      exact ⟨wf,old,valid,⟨Nat.le_refl _,fun _ _ => rfl⟩,Nat.lt_of_lt_of_le ready bound,agree j ready⟩
    next => contradiction
  | neg p ih =>
    cases left : visit inputs s p with
    | none => simp [visit,left] at done
    | some child =>
      obtain ⟨s₁,j⟩ := child
      simp [visit,left] at done
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp done.symm
      obtain ⟨wf₁,m₁,v₁,e₁,hj,x⟩ := ih _ _ _ _ wf valid bound agree left
      have safe : InRange s₁.nodes (.neg j) := by simpa [InRange,refs] using hj
      obtain ⟨m₂,v₂,e₂,root,y⟩ := insert_meaning s₁ wf₁ _ safe atom m₁ v₁
      exact ⟨(insert_add s₁ wf₁ _ safe).2.1,m₂,v₂,compose e₁ e₂,root,by simpa [meaning,eval,x] using y⟩
  | join k p q lp rq =>
    cases left : visit inputs s p with
    | none => simp [visit,left] at done
    | some child =>
      obtain ⟨s₁,j⟩ := child
      cases right : visit inputs s₁ q with
      | none => simp [visit,left,right] at done
      | some child =>
        obtain ⟨s₂,l⟩ := child
        simp [visit,left,right] at done
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp done.symm
        obtain ⟨wf₁,m₁,v₁,e₁,hj,x⟩ := lp _ _ _ _ wf valid bound agree left
        have stillAgrees : ∀ a, a < inputs → m₁ a = seed a :=
          fun a h => (e₁.old a (Nat.lt_of_lt_of_le h bound)).trans (agree a h)
        obtain ⟨wf₂,m₂,v₂,e₂,hl,y⟩ :=
          rq _ _ _ _ wf₁ v₁ (Nat.le_trans bound e₁.size) stillAgrees right
        obtain ⟨wf₃,m₃,v₃,e₃,root,z⟩ :=
          finish_sound k s₂ j l atom m₂ wf₂ v₂ (Nat.lt_of_lt_of_le hj e₂.size) hl
        exact ⟨wf₃,m₃,v₃,compose (compose e₁ e₂) e₃,root,
          by simpa [eval,e₂.old j hj,x,y] using z⟩

/-- Successful traversal builds the Boolean spine directly. New nodes and
cache hits preserve every original root under every initial interpretation.
The result has the meaning of the entire expression at those original roots. -/
theorem lower_sound [DecidableEq A] (t : Expr) (atom : A → Bool)
    (s out : Arena A) (i : Nat) (old : Nat → Bool) (wf : WellFormed s)
    (valid : Good atom old s.nodes) (done : lower s t = some (out,i)) :
    WellFormed out ∧ ∃ next, Good atom next out.nodes ∧
      Extends old next s.nodes.length out.nodes.length ∧ i < out.nodes.length ∧ next i = eval old t :=
  visit_sound t s.nodes.length old atom s out i old wf valid (Nat.le_refl _) (fun _ _ => rfl) done

private theorem projected_valid (f : A → B) (atom : B → Bool) (m : Nat → Bool) (g : Graph A)
    (prior : ScalarNodes.valid (fun a => atom (f a)) m g) :
    ScalarNodes.valid atom m (StructuralProjection.graphMap f g) := by
  intro i n found
  simp only [StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at found
  obtain ⟨raw,atRaw,rfl⟩ := found
  have h := prior i raw atRaw
  cases raw <;> exact h

/-- A counterexample satisfies the original signed premises and falsifies the
returned root. Expanding those requirements preserves a branch for every
such assignment. A valid limb certificate on every branch rules it out. -/
theorem replay_claim (t : Expr) (s out : Arena (List Int)) (root : Nat)
    (xs : List Int) (old : Nat → Bool) (wf : WellFormed s)
    (good : Good (fun a => nonnegative xs (Prefix.rowOf a)) old s.nodes)
    (built : lower s t = some (out,root)) (premises : List (Nat × Bool))
    (assumed : ∀ i b, (i,b) ∈ premises → i < s.nodes.length ∧ old i = b)
    (plan : Prefix.Plan Nat) (matched : matchesGraph (StructuralProjection.graphMap Prefix.rowOf out.nodes) plan)
    (branches : Branches) (expanded : Prefix.expansion ((root,false)::premises) plan = some branches)
    (certified : ∀ rows ∈ branches, ∃ weights, Limbs.limbCertifies rows weights xs.length = true) :
    eval old t = true := by
  obtain ⟨_,next,final,extended,_,value⟩ := lower_sound t _ s out root old wf good built
  cases falsified : eval old t with
  | true => rfl
  | false =>
    have facts : ∀ i b, (i,b) ∈ (root,false)::premises → next i = b := by
      intro i b member
      rcases List.mem_cons.mp member with rootEq | premise
      · cases rootEq; exact value.trans falsified
      · obtain ⟨bound,satisfied⟩ := assumed i b premise
        exact (extended.old i bound).trans satisfied
    have valid := projected_valid Prefix.rowOf (nonnegative xs) next out.nodes final.values
    obtain ⟨rows,member,passes⟩ :=
      Prefix.from_roots _ plan xs next branches facts (plan_agrees _ _ _ valid _ matched) expanded
    obtain ⟨weights,checked⟩ := certified rows member
    exact False.elim (certifies_sound rows weights xs (Limbs.limbCertifies_sound _ _ _ checked) passes)

end NativeProof.BooleanTraversal
