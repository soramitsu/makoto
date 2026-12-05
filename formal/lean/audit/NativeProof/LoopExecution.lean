import audit.NativeProof.LoopGoal
import audit.NativeProof.BranchExecution
import audit.NativeProof.Descent
import audit.NativeProof.AssumptionLedger

namespace NativeProof.LoopExecution
open BranchExecution

structure Test where
  op : Descent.Relation
  left : Expr
  right : Expr

def locals (n i : Int) : Nat → Int := fun slot => if slot = 0 then n else i
def Test.holds (p : Test) (n i : Int) := Descent.holds p.op (p.left.value (locals n i)) (p.right.value (locals n i))
instance (p : Test) (n i : Int) : Decidable (p.holds n i) := by
  unfold Test.holds; cases p.op <;> unfold Descent.holds <;> infer_instance

/-- Projection for a scalar Core While: initializer, calculated head flag,
checked assignment, and the specification expressions at their actual sites. -/
structure Code where
  initial : Expr
  guard : Test
  update : Expr
  invariant : Test
  measure : Expr
  assertion : Test

def first (p : Code) (n : Int) := p.initial.value (locals n 0)
def condition (p : Code) (n i : Int) := decide (p.guard.holds n i)
def next (p : Code) (n i : Int) := p.update.value (locals n i)
def rank (p : Code) (n i : Int) := p.measure.value (locals n i)
def word (x : Int) : Prop := 0 ≤ x ∧ x ≤ 4294967295
def valid (p : Code) (n i : Int) : Prop := word i ∧ p.invariant.holds n i

/-- Transfer conditions refer to the computed head Boolean and the value
actually stored by the assignment. The executable update must fit its width. -/
structure Checked (p : Code) (n : Int) : Prop where
  entry : valid p n (first p n)
  safe : ∀ i, valid p n i → condition p n i = true → word (next p n i)
  preserved : ∀ i, valid p n i → condition p n i = true → word (next p n i) →
    p.invariant.holds n (next p n i)
  descends : ∀ i, valid p n i → condition p n i = true → valid p n (next p n i) →
    0 ≤ rank p n i ∧ rank p n (next p n i) < rank p n i
  exit : ∀ i, valid p n i → condition p n i = false → p.assertion.holds n i

def lowered (p : Code) (n : Int) : LoopGoal.Loop Int where
  head i := some (condition p n i,i)
  body i := some (next p n i)
  invariants i := [valid p n i]
  arity := 1
  measure i _ := rank p n i

private theorem four (a b c d : Prop) : BranchGoal.Holds [a,b,c,d] ↔ a ∧ b ∧ c ∧ d := by
  simp only [BranchGoal.Holds,List.forall_mem_cons]
  simp

def lower_checked (p : Code) (n : Int) (checked : Checked p n) :
    LoopGoal.Checked (lowered p n) (first p n) := by
  refine ⟨[],by simp [BranchGoal.Holds],?_,fun i j => [valid p n i, condition p n i = true,
    j = next p n i, word j],?_,?_,?_⟩
  · simpa [lowered,LoopGoal.obligations,BranchGoal.Holds,LoopGoal.entryBefore] using checked.entry
  · intro i m j inv head body
    simp only [lowered,List.forall_mem_singleton,BranchGoal.Holds] at inv
    have h : condition p n i = true ∧ i = m := by simpa [lowered,LoopGoal.backTrue] using head
    obtain ⟨edge,rfl⟩ := h
    have eq : next p n i = j := by simpa [lowered] using body
    subst j
    exact (four ..).mpr ⟨inv,edge,rfl,checked.safe i inv edge⟩
  · intro i m j _ _ _
    simp only [lowered,LoopGoal.obligations,LoopGoal.backBefore,if_true,and_true]
    intro facts
    obtain ⟨pre,taken,rfl,safe⟩ := (four ..).mp facts
    exact ⟨safe,checked.preserved _ pre taken safe⟩
  · intro i m j inv head body facts established
    obtain ⟨pre,taken,rfl,safe⟩ := (four ..).mp facts
    have post : valid p n _ := established _ (.head _)
    have change := checked.descends _ pre taken post
    change Measure.claim 1 _ _
    apply (Measure.at_index ..).mpr
    exact ⟨0,by decide,by omega,change⟩

/-- A trace contains the reached pre-head states in order, including the
final pre-head where the flag is false. A checked unsigned operation cannot
write an out-of-range value to the next frame. -/
inductive Run (p : Code) (n : Int) : Int → List Int → Int → Prop where
  | done (stopped : condition p n i = false) : Run p n i [i] i
  | step (go : condition p n i = true) (safe : word (next p n i))
      (rest : Run p n (next p n i) trace final) : Run p n i (i::trace) final

theorem realized (p : Code) (n : Int) (checks : Checked p n)
    (run : LoopGoal.Execution (lowered p n) i out) (pre : valid p n i) :
    ∃ trace final, out = some final ∧ Run p n i trace final := by
  induction run with
  | headReturn h => contradiction
  | @exit i final h =>
    have eq : condition p n i = false ∧ i = final := by simpa [lowered] using h
    obtain ⟨no,rfl⟩ := eq
    exact ⟨_,_,rfl,.done no⟩
  | bodyReturn _ b => contradiction
  | @again i m j out h b _ ih =>
    have eq : condition p n i = true ∧ i = m := by simpa [lowered] using h
    obtain ⟨go,rfl⟩ := eq
    have shift : next p n i = j := by simpa [lowered] using b
    subst j
    have safe := checks.safe i pre go
    obtain ⟨trace,final,eq,tail⟩ := ih ⟨safe,checks.preserved _ pre go safe⟩
    exact ⟨_,_,eq,.step go safe tail⟩

theorem all_reached (p : Code) (n : Int) (checks : Checked p n) (r : Run p n i trace final)
    (pre : valid p n i) : (∀ j ∈ trace, valid p n j) ∧ p.assertion.holds n final := by
  induction r with
  | done no => exact ⟨by simpa using pre,checks.exit _ pre no⟩
  | step go safe _ ih =>
    obtain ⟨states,exit⟩ := ih ⟨safe,checks.preserved _ pre go safe⟩
    exact ⟨List.forall_mem_cons.mpr ⟨pre,states⟩,exit⟩

theorem terminates (p : Code) (n : Int) (checks : Checked p n) :
    ∃ trace final, Run p n (first p n) trace final ∧
      (∀ j ∈ trace, valid p n j) ∧ p.assertion.holds n final := by
  obtain ⟨_,run,_⟩ := LoopGoal.terminates _ _ (lower_checked p n checks)
  obtain ⟨trace,final,_,r⟩ := realized p n checks run checks.entry
  exact ⟨trace,final,r,all_reached _ _ checks r checks.entry⟩

end NativeProof.LoopExecution
