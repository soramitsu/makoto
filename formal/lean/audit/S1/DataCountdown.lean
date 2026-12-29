import DataGoalMeaning

/-! Specification tables in dependency order with a guarded countdown.
    Interpret the equations even on empty argument lists and negative
    indices. Definitions following a countdown can use its result. -/
namespace Makoto.S1.Raw.Full.Goal.Countdown
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def prior (i j : Nat) := decide (j < i)

def decreasing (i : Nat) : Spec → Bool
  | ⟨.Call j [a,⟨.Binary .Sub ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩],.MathInt,_⟩ =>
    i == j && says (prior i) a
  | _ => false

def step (i : Nat) : Spec → Bool
  | ⟨.Binary _ a b,_,_⟩ => step i a && step i b
  | ⟨.If a b c,_,_⟩ => step i a && step i b && step i c
  | e => says (prior i) e || decreasing i e

def guarded (i : Nat) : Spec → Bool
  | ⟨.If ⟨.Binary .Le ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩ x y,.MathInt,_⟩ =>
    says (prior i) x && step i y
  | _ => false

def admitted (i : Nat) (f : SpecFn) : Bool :=
  says (prior i) f.body ||
    (decide (f.params = [0,1] ∧ f.ret = .MathInt) && guarded i f.body)

def recognized (p : Program) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => admitted i f

def depth (xs : List Image) : Nat := ((xs[1]?).getD Image.unit).num.toNat

abbrev smaller (j : Nat) (ys : List Image) (i : Nat) (xs : List Image) : Prop :=
  j < i ∨ (j = i ∧ depth ys < depth xs)

def agree (M N : Meaning) (i : Nat) (xs : List Image) : Prop :=
  ∀ j ys, smaller j ys i xs →
    @Meaning.value M j ys = @Meaning.value N j ys ∧
    @Meaning.truth M j ys = @Meaning.truth N j ys

variable {p : Program} {i : Nat} {xs : List Image} {M N : Meaning} {v : View}
  {e : Spec} {f : SpecFn}

theorem agree.priorSame (h : agree M N i xs) : Same M N (prior i) := by
  intro j lt
  have l := of_decide_eq_true lt
  exact ⟨funext fun ys => (h _ ys (.inl l)).1,funext fun ys => (h _ ys (.inl l)).2⟩

private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0

theorem agree.call (h : agree M N i xs) (good : decreasing i e = true)
    (lt : ((v.cur 1).num - 1).toNat < depth xs) :
    @mean M p v e = @mean N p v e := by
  unfold decreasing at good
  split at good <;> try contradiction
  rename_i j a _ _ _ _
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨rfl,ok⟩ := good
  have math : isBool p .MathInt = false := rfl
  have sub : ∀ a b : Image, meanBinary .Sub false a b = .int (a.num - b.num) := fun _ _ => rfl
  simp only [mean,means,math,Bool.false_eq_true,if_false,one,Option.getD_some,sub,
    Image.numInt,h.priorSame.mean a v ok]
  exact (h i [@mean N p v a, .int ((v.cur 1).num - 1)] (.inr ⟨rfl,lt⟩)).1

theorem agree.stepMean (h : agree M N i xs)
    (lt : ((v.cur 1).num - 1).toNat < depth xs) (e : Spec) (ok : step i e = true) :
    @mean M p v e = @mean N p v e := by
  unfold step at ok
  split at ok
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,h.stepMean lt _ a,h.stepMean lt _ b]
  · simp only [Bool.and_eq_true] at ok
    simp only [mean,h.stepMean lt _ ok.1.1,h.stepMean lt _ ok.1.2,h.stepMean lt _ ok.2]
  · rcases Bool.or_eq_true_iff.mp ok with base | call
    · exact h.priorSame.mean _ v base
    · exact h.call call lt
termination_by sizeOf e

theorem body (h : agree M N i xs) (ok : admitted i f = true) :
    @mean M p (.given f xs) f.body = @mean N p (.given f xs) f.body := by
  rcases Bool.or_eq_true_iff.mp ok with base | checked
  · exact h.priorSame.mean _ _ base
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨params,_⟩,g⟩ := checked
  have d : depth xs = ((View.given f xs).cur 1).num.toNat := by
    match xs with
    | [] | [_] | _::_::_ => simp [depth,View.given,params,List.lookup_cons]
  generalize f.body = term at g ⊢
  unfold guarded at g
  split at g <;> try contradiction
  obtain ⟨base,recStep⟩ := Bool.and_eq_true_iff.mp g
  simp only [mean,meanBinary,intOp,compared,zero,Option.getD_some,Image.numInt,
    judgedYes,h.priorSame.mean _ _ base]
  unfold either
  split
  · rfl
  · exact h.stepMean (by omega) _ recStep

/-- The fallback outside the smaller calls is unobservable in an admitted
    body. It gives a total interpretation without postulating termination. -/
noncomputable def value (p : Program) (i : Nat) (xs : List Image) : Image :=
  match p.specFns[i]? with
  | none => .unit
  | some f =>
    let invoke := fun j ys => if _h : smaller j ys i xs then value p j ys else Image.unit
    @mean ⟨invoke,fun j ys => (invoke j ys).yes⟩ p (.given f xs) f.body
termination_by (i, depth xs)
decreasing_by
  rcases _h with h|⟨rfl,h⟩
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ h

@[reducible] noncomputable def model (p : Program) : Meaning := ⟨value p,fun i xs => (value p i xs).yes⟩

private theorem checked (ok : recognized p = true) (atFn : p.specFns[i]? = some f) :
    admitted i f = true :=
  List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr atFn)

theorem follows (ok : recognized p = true) : Follows p (model p) := by
  intro i f xs atFn
  suffices same : value p i xs = @mean (model p) p (.given f xs) f.body from
    ⟨same,iff_of_eq (congrArg Image.yes same)⟩
  rw [value,atFn]
  apply body _ (checked ok atFn)
  intro j ys smaller'
  simp only [dif_pos smaller']
  exact ⟨rfl,rfl⟩

/-- Even malformed argument lists and arguments outside the precondition
    have a unique value at every index in the table. -/
theorem unique (ok : recognized p = true) (a : Follows p M) (b : Follows p N)
    (i : Nat) (xs : List Image) (bound : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs := by
  have atFn : p.specFns[i]? = some p.specFns[i] := List.getElem?_eq_getElem bound
  have same : agree M N i xs := by
    intro j ys small
    have inside : j < p.specFns.length := by unfold smaller at small; omega
    exact unique ok a b j ys inside
  have eq := body same (checked ok atFn) (p := p) (xs := xs)
  exact ⟨(a _ _ _ atFn).1.trans (eq.trans (b _ _ _ atFn).1.symm),
    propext ((a _ _ _ atFn).2.trans ((iff_of_eq (congrArg Image.yes eq)).trans (b _ _ _ atFn).2.symm))⟩
termination_by (i, depth xs)
decreasing_by
  rcases small with h|⟨rfl,h⟩
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ h

#print axioms follows
#print axioms unique

end Makoto.S1.Raw.Full.Goal.Countdown
