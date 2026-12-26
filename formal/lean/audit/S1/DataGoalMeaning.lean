import DataGoalSpec

/-! The theorems about obligations hold for every meaning of the specification
    functions. This file shows that a package has one that follows its
    definitions, and only one, if none of these functions calls itself,
    directly or through others, and `mean` covers every form in their bodies. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

mutual
/-- Every call in the expression is one of a function in `S`, and `mean` gives
    no part of it a dummy value because of its form. -/
def says (S : Nat → Bool) : Spec → Bool
  | ⟨.Call i xs,_,_⟩ => S i && saysAll S xs
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Field a _,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩
  | ⟨.Repeat a _,_,_⟩ | ⟨.Some a,_,_⟩ | ⟨.Tag a,_,_⟩ => says S a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Let _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ => says S a && says S b
  | ⟨.If a b c,_,_⟩ | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ => says S a && says S b && says S c
  | ⟨.Machine _ _ [a],_,_⟩ => says S a
  | ⟨.Machine _ _ [a,b],_,_⟩ => says S a && says S b
  | ⟨.SeqLit xs,_,_⟩ | ⟨.Array xs,_,_⟩ | ⟨.Struct _ xs,_,_⟩ | ⟨.Variant _ _ xs,_,_⟩ => saysAll S xs
  | ⟨.Match a arms,_,_⟩ => says S a && saysArms S arms
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ => saysBinders S bs && says S a
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Int _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩
  | ⟨.SeqEmpty,_,_⟩ | ⟨.None,_,_⟩ => true
  | _ => false
def saysAll (S : Nat → Bool) : List Spec → Bool
  | [] => true
  | x::xs => says S x && saysAll S xs
def saysArms (S : Nat → Bool) : List SpecArm → Bool
  | [] => true
  | ⟨_,a⟩::rest => says S a && saysArms S rest
def saysBinders (S : Nat → Bool) : List Binder → Bool
  | [] => true
  | ⟨_,_,_,some (lo,hi)⟩::bs => says S lo && says S hi && saysBinders S bs
  | ⟨_,_,_,none⟩::bs => saysBinders S bs
end

variable {p : Program} {M N : Meaning} {S : Nat → Bool}

/-- A body with one of these forms is refused. `mean` has only a dummy value for them. -/
theorem dummyRefused (a b c : Spec) (t : Ty) (s : Span) (op : MachineOp) (w : IntTy) (xs : List Spec) :
    says S ⟨.Result,t,s⟩ = false ∧ says S ⟨.SelfValue,t,s⟩ = false ∧ says S ⟨.Coerce a,t,s⟩ = false ∧
    says S ⟨.SeqPush a b,t,s⟩ = false ∧ says S ⟨.SeqConcat a b,t,s⟩ = false ∧ says S ⟨.Capacity a,t,s⟩ = false ∧
    says S ⟨.MapEmpty,t,s⟩ = false ∧ says S ⟨.MapInsert a b c,t,s⟩ = false ∧ says S ⟨.MapRemove a b,t,s⟩ = false ∧
    says S ⟨.MapGet a b,t,s⟩ = false ∧ says S ⟨.MapDom a,t,s⟩ = false ∧ says S ⟨.SetEmpty,t,s⟩ = false ∧
    says S ⟨.SetInsert a b,t,s⟩ = false ∧ says S ⟨.SetRemove a b,t,s⟩ = false ∧ says S ⟨.SetContains a b,t,s⟩ = false ∧
    says S ⟨.SetLen a,t,s⟩ = false ∧ says S ⟨.Machine op w [],t,s⟩ = false ∧ says S ⟨.Machine op w (a::b::c::xs),t,s⟩ = false := by
  simp only [says,and_self]

/-- Two meanings that agree on the functions in `S`. -/
def Same (M N : Meaning) (S : Nat → Bool) : Prop :=
  ∀ i, S i = true → @Meaning.value M i = @Meaning.value N i ∧ @Meaning.truth M i = @Meaning.truth N i

section
local macro "both" h:ident : tactic => `(tactic| simp only [says,saysAll,saysArms,saysBinders,Bool.and_eq_true] at $h:ident)
mutual
theorem Same.mean (h : Same M N S) : ∀ (e : Spec) (v : View), says S e = true → @Goal.mean M p v e = @Goal.mean N p v e
  | ⟨.Call i xs,ty,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.means xs v ok.2,(h i ok.1).1,(h i ok.1).2]
  | ⟨.Old a,_,_⟩,v,ok | ⟨.Lift a,_,_⟩,v,ok | ⟨.Not a,_,_⟩,v,ok | ⟨.Neg a,_,_⟩,v,ok | ⟨.Field a _,_,_⟩,v,ok
  | ⟨.View a,_,_⟩,v,ok | ⟨.SeqLen a,_,_⟩,v,ok | ⟨.Repeat a _,_,_⟩,v,ok | ⟨.Some a,_,_⟩,v,ok | ⟨.Tag a,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok]
  | ⟨.Binary _ a b,_,_⟩,v,ok | ⟨.SeqIndex a b,_,_⟩,v,ok | ⟨.Let _ a b,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok.1,h.mean b _ ok.2]
  | ⟨.If a b c,_,_⟩,v,ok | ⟨.SeqUpdate a b c,_,_⟩,v,ok | ⟨.SeqSubrange a b c,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok.1.1,h.mean b _ ok.1.2,h.mean c _ ok.2]
  | ⟨.Machine _ _ [a],_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok]
  | ⟨.Machine _ _ [a,b],_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok.1,h.mean b _ ok.2]
  | ⟨.SeqLit xs,_,_⟩,v,ok | ⟨.Array xs,_,_⟩,v,ok | ⟨.Struct _ xs,_,_⟩,v,ok | ⟨.Variant _ _ xs,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.means xs v ok]
  | ⟨.Match a arms,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean,h.mean a _ ok.1,h.arms arms _ _ _ _ ok.2]
  | ⟨.Forall bs a,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean]
    exact congrArg judged (propext (h.spread bs v ok.1 fun w => by rw [h.mean a w ok.2]))
  | ⟨.Exists bs a,_,_⟩,v,ok => by
    both ok
    simp only [Goal.mean]
    exact congrArg judged (propext (h.found bs v ok.1 fun w => by rw [h.mean a w ok.2]))
  | ⟨.Local _,_,_⟩,_,_ | ⟨.Bound _,_,_⟩,_,_ | ⟨.Result,_,_⟩,_,_ | ⟨.Int _,_,_⟩,_,_ | ⟨.Bool _,_,_⟩,_,_ | ⟨.Unit,_,_⟩,_,_
  | ⟨.IntMin _,_,_⟩,_,_ | ⟨.IntMax _,_,_⟩,_,_ | ⟨.SeqEmpty,_,_⟩,_,_ | ⟨.None,_,_⟩,_,_ | ⟨.Machine _ _ [],_,_⟩,_,_
  | ⟨.Machine _ _ (_::_::_::_),_,_⟩,_,_ | ⟨.SelfValue,_,_⟩,_,_ | ⟨.Coerce _,_,_⟩,_,_ | ⟨.SeqPush _ _,_,_⟩,_,_
  | ⟨.SeqConcat _ _,_,_⟩,_,_ | ⟨.MapEmpty,_,_⟩,_,_ | ⟨.MapInsert _ _ _,_,_⟩,_,_ | ⟨.MapRemove _ _,_,_⟩,_,_
  | ⟨.MapGet _ _,_,_⟩,_,_ | ⟨.MapDom _,_,_⟩,_,_ | ⟨.SetEmpty,_,_⟩,_,_ | ⟨.SetInsert _ _,_,_⟩,_,_ | ⟨.SetRemove _ _,_,_⟩,_,_
  | ⟨.SetContains _ _,_,_⟩,_,_ | ⟨.SetLen _,_,_⟩,_,_ | ⟨.Capacity _,_,_⟩,_,_ => by simp only [Goal.mean]
theorem Same.means (h : Same M N S) : ∀ (xs : List Spec) (v : View), saysAll S xs = true →
    @Goal.means M p v xs = @Goal.means N p v xs
  | [],_,_ => by simp only [Goal.means]
  | x::xs,v,ok => by both ok; simp only [Goal.means,h.mean x v ok.1,h.means xs v ok.2]
theorem Same.arms (h : Same M N S) : ∀ (as : List SpecArm) (v : View) (ty on : Ty) (d : Image), saysArms S as = true →
    @Goal.meanArms M p v ty on d as = @Goal.meanArms N p v ty on d as
  | [],_,_,_,_,_ => by simp only [Goal.meanArms]
  | ⟨_,a⟩::rest,v,ty,on,d,ok => by
    both ok; simp only [Goal.meanArms,h.mean a _ ok.1,h.arms rest v ty on d ok.2]
theorem Same.spread (h : Same M N S) : ∀ (bs : List Binder) (v : View) {K L : View → Prop}, saysBinders S bs = true →
    (∀ w, K w ↔ L w) → (@Goal.spread M p bs v K ↔ @Goal.spread N p bs v L)
  | [],v,_,_,_,same => by simp only [Goal.spread]; exact same v
  | ⟨_,_,_,some (lo,hi)⟩::bs,v,_,_,ok,same => by
    both ok; simp only [Goal.spread,h.mean lo v ok.1.1,h.mean hi v ok.1.2]
    exact forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => h.spread bs _ ok.2 same
  | ⟨_,_,_,none⟩::bs,v,_,_,ok,same => by
    both ok; simp only [Goal.spread]
    exact forall_congr' fun d => imp_congr_right fun _ => h.spread bs _ ok same
theorem Same.found (h : Same M N S) : ∀ (bs : List Binder) (v : View) {K L : View → Prop}, saysBinders S bs = true →
    (∀ w, K w ↔ L w) → (@Goal.found M p bs v K ↔ @Goal.found N p bs v L)
  | [],v,_,_,_,same => by simp only [Goal.found]; exact same v
  | ⟨_,_,_,some (lo,hi)⟩::bs,v,_,_,ok,same => by
    both ok; simp only [Goal.found,h.mean lo v ok.1.1,h.mean hi v ok.1.2]
    exact exists_congr fun n => and_congr_right fun _ => and_congr_right fun _ => h.found bs _ ok.2 same
  | ⟨_,_,_,none⟩::bs,v,_,_,ok,same => by
    both ok; simp only [Goal.found]
    exact exists_congr fun d => and_congr_right fun _ => h.found bs _ ok same
end
end

/-- The parameters of a specification function have the arguments as values. -/
def View.given (g : SpecFn) (args : List Image) : View :=
  let cur := fun l => ((g.params.zip args).lookup l).getD .unit
  ⟨cur,cur,.unit,fun _ => .unit⟩

/-- The meaning satisfies the defining equation of every function. It holds for
    all arguments, also those that a `requires` clause excludes. -/
def Follows (p : Program) (M : Meaning) : Prop := ∀ (i : Nat) (g : SpecFn) (args : List Image), p.specFns[i]? = some g →
  @Meaning.value M i args = @mean M p (.given g args) g.body ∧
  (@Meaning.truth M i args ↔ (@mean M p (.given g args) g.body).yes)

/-- Every call in a body is one of a function on a lower level, and every body
    stays inside the forms that `mean` covers. -/
def grounded (p : Program) (level : Nat → Nat) : Bool := p.specFns.zipIdx.all fun (g,i) =>
  says (fun j => decide (j < p.specFns.length) && decide (level j < level i)) g.body

theorem calls {level : Nat → Nat} (h : grounded p level = true) {i : Nat} {g : SpecFn} (at' : p.specFns[i]? = some g) :
    says (fun j => decide (j < p.specFns.length) && decide (level j < level i)) g.body = true := by
  simp only [grounded,List.all_eq_true] at h
  exact h (g,i) (List.mem_zipIdx_iff_getElem?.mpr at')

/-- The definitions unfolded `n` times. -/
@[reducible] noncomputable def unfolded (p : Program) : Nat → Meaning
  | 0 => ⟨fun _ _ => .unit,fun _ _ => False⟩
  | n+1 =>
    let value := fun i args => match p.specFns[i]? with | some g => @mean (unfolded p n) p (.given g args) g.body | none => .unit
    ⟨value,fun i args => (value i args).yes⟩

theorem unfoldedValue {n i : Nat} {args : List Image} : @Meaning.value (unfolded p (n+1)) i args =
    match p.specFns[i]? with | some g => @mean (unfolded p n) p (.given g args) g.body | none => .unit := rfl
theorem unfoldedTruth {n i : Nat} {args : List Image} : @Meaning.truth (unfolded p (n+1)) i args =
    (@Meaning.value (unfolded p (n+1)) i args).yes := rfl

theorem settled {level : Nat → Nat} (h : grounded p level = true) : ∀ (k n m i : Nat), level i < k → level i < n → level i < m →
    @Meaning.value (unfolded p n) i = @Meaning.value (unfolded p m) i ∧
    @Meaning.truth (unfolded p n) i = @Meaning.truth (unfolded p m) i
  | 0,_,_,_,low,_,_ => absurd low (Nat.not_lt_zero _)
  | k+1,0,_,_,_,low,_ | k+1,_+1,0,_,_,_,low => absurd low (Nat.not_lt_zero _)
  | k+1,n+1,m+1,i,low,ln,lm => by
    have one : @Meaning.value (unfolded p (n+1)) i = @Meaning.value (unfolded p (m+1)) i := by
      funext args
      rw [unfoldedValue,unfoldedValue]
      split
      · rename_i g at'
        refine Same.mean (S := fun j => decide (j < p.specFns.length) && decide (level j < level i)) (fun j below => ?_) _ _ (calls h at')
        simp only [Bool.and_eq_true,decide_eq_true_eq] at below
        exact settled h k n m j (by omega) (by omega) (by omega)
      · rfl
    exact ⟨one,by funext args; rw [unfoldedTruth,unfoldedTruth,one]⟩

/-- The meaning that the definitions give. -/
@[reducible] noncomputable def meaning (p : Program) (level : Nat → Nat) : Meaning :=
  ⟨fun i => @Meaning.value (unfolded p (level i + 1)) i,fun i => @Meaning.truth (unfolded p (level i + 1)) i⟩

theorem meaningFollows {level : Nat → Nat} (h : grounded p level = true) : Follows p (meaning p level) := by
  intro i g args at'
  have body : @mean (unfolded p (level i)) p (.given g args) g.body = @mean (meaning p level) p (.given g args) g.body := by
    refine Same.mean (fun j below => ?_) _ _ (calls h at')
    simp only [Bool.and_eq_true,decide_eq_true_eq] at below
    exact settled h (level j + 1) (level i) (level j + 1) j (by omega) below.2 (by omega)
  constructor
  · show @Meaning.value (unfolded p (level i + 1)) i args = _
    rw [unfoldedValue,at']; exact body
  · show @Meaning.truth (unfolded p (level i + 1)) i args ↔ _
    rw [unfoldedTruth,unfoldedValue,at']; exact iff_of_eq (congrArg Image.yes body)

/-- Two meanings that follow the definitions agree on every function. -/
theorem meaningUnique {level : Nat → Nat} (h : grounded p level = true) (one : Follows p M) (two : Follows p N) :
    ∀ (k i : Nat), level i < k → i < p.specFns.length →
      @Meaning.value M i = @Meaning.value N i ∧ @Meaning.truth M i = @Meaning.truth N i
  | 0,_,low,_ => absurd low (Nat.not_lt_zero _)
  | k+1,i,low,inside => by
    have at' : p.specFns[i]? = some p.specFns[i] := List.getElem?_eq_getElem inside
    have body : ∀ args, @mean M p (.given p.specFns[i] args) p.specFns[i].body = @mean N p (.given p.specFns[i] args) p.specFns[i].body := by
      intro args
      refine Same.mean (fun j below => ?_) _ _ (calls h at')
      simp only [Bool.and_eq_true,decide_eq_true_eq] at below
      exact meaningUnique h one two k j (by omega) below.1
    constructor
    · funext args; rw [(one i _ args at').1,(two i _ args at').1,body args]
    · funext args; exact propext ((one i _ args at').2.trans ((by rw [body args]) : _ ↔ _) |>.trans (two i _ args at').2.symm)

#print axioms meaningFollows
#print axioms meaningUnique
end Makoto.S1.Raw.Full.Goal
