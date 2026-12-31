import HostSearchModel
import HostTypedIndexCases

/-! Reconstruct the actual domain declaration of every called
    specification function. Unknown guards receive no permission. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

inductive Role where
  | free
  | divisor
  | visit
  deriving DecidableEq

def nonzero : Spec → Bool
  | ⟨.Binary .Ne ⟨.Local 1,.Int .I32,_⟩ ⟨.Int "0",.Int .I32,_⟩,.Bool,_⟩ => true
  | _ => false

def route (g : SpecFn) : Option Role :=
  match g.requires with
  | [] => some .free
  | [c] =>
    if g.params = [0,1] then
      if nonzero c.prop then some .divisor
      else if requiresTotal c.prop then some .visit else none
    else none
  | _ => none

def Inputs : Role → List Image → Prop
  | .free,_ => True
  | .divisor,args => ∃ x y, y ≠ 0 ∧ args = [.int x,.int y]
  | .visit,args => ∃ xs i, Inside xs i ∧ args = [row xs,.int i]

def Permit (p : Schema.Program) (i : Nat) (ds : List Image) :=
  ∃ g role, p.specFns[i]? = some g ∧ route g = some role ∧ Inputs role ds

def target (p : Schema.Program) (i : Nat) (role : Role) : Bool :=
  p.specFns[i]?.any fun g => decide (route g = some role)

theorem allowed {role : Role} (idx : target p i role = true) (args : Inputs role ds) :
    Permit p i ds := by
  obtain ⟨decl,atFn,kind⟩ := (Option.any_eq_true ..).mp idx
  exact ⟨decl,role,atFn,of_decide_eq_true kind,args⟩

theorem openCall (idx : target p i .free = true) : Permit p i ds := allowed idx trivial

theorem division (rt : route g = some .divisor) :
    g.params = [0,1] ∧ ∃ c, g.requires = [c] ∧ nonzero c.prop = true := by
  unfold route at rt
  split at rt <;> try contradiction
  rename_i item clause
  split at rt <;> try contradiction
  rename_i two
  split at rt
  · exact ⟨two,item,clause,by assumption⟩
  split at rt <;> contradiction

theorem visiting (rt : route g = some .visit) :
    g.params = [0,1] ∧ ∃ c, g.requires = [c] ∧ requiresTotal c.prop = true := by
  unfold route at rt
  split at rt <;> try contradiction
  rename_i item clause
  split at rt <;> try contradiction
  rename_i two
  split at rt <;> try contradiction
  split at rt <;> try contradiction
  exact ⟨two,item,clause,by assumption⟩

theorem discharged (m : Meaning) (permit : Permit p i ds) (idx : p.specFns[i]? = some g)
    (mem : c ∈ g.requires) : (@mean m p (.given g ds) c.prop).yes := by
  obtain ⟨decl,role,atFn,rt,inputs⟩ := permit
  cases Option.some.inj (atFn.symm.trans idx)
  cases role with
  | free =>
    unfold route at rt
    split at rt <;> try contradiction
    · rename_i none
      rw [none] at mem
      contradiction
    all_goals repeat (split at rt <;> try contradiction)
  | divisor =>
    obtain ⟨params,item,req,shape⟩ := division rt
    obtain ⟨x,y,nz,rfl⟩ := inputs
    rw [req,List.mem_singleton] at mem
    subst c
    unfold nonzero at shape
    split at shape <;> try contradiction
    rename_i body
    have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
    have flag : isBool p (.Int .I32) = false := rfl
    rw [body]
    simp [mean,meanBinary,View.given,params,flag,zero,Image.yes,Image.int,List.lookup_cons,nz]
  | visit =>
    obtain ⟨params,item,req,shape⟩ := visiting rt
    obtain ⟨xs,j,ok,rfl⟩ := inputs
    rw [req,List.mem_singleton] at mem
    subst c
    exact (indexGuard params shape xs j).2 ok.2

#print axioms allowed
#print axioms discharged
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands


/-! Definedness of each selected path within a specification body.
    A call must supply admissible inputs for the next body. Sequential
    ranges have separate views, and both update and slicing are checked. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

def HasIndex (d : Image) (i : Int) := 0 ≤ i ∧ i < d.children.length
def HasRange (d : Image) (i j : Int) := 0 ≤ i ∧ i ≤ j ∧ j ≤ d.children.length

mutual
noncomputable def Defined (p : Schema.Program) (m : Meaning) (v : View) : Spec → Prop
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.SeqEmpty,_,_⟩ => True
  | ⟨.Int text,_,_⟩ => text.toInt?.isSome = true
  | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.SeqLen a,_,_⟩ => Defined p m v a
  | ⟨.Binary op a b,_,_⟩ =>
    Defined p m v a ∧ Defined p m v b ∧
      (op = .Div ∨ op = .Mod → (@mean m p v b).num ≠ 0)
  | ⟨.SeqPush a b,_,_⟩ | ⟨.Machine .AddWrap .U8 [a,b],_,_⟩
  | ⟨.Machine .BitXor .U32 [a,b],_,_⟩ => Defined p m v a ∧ Defined p m v b
  | ⟨.Machine .Cast .U8 [a],_,_⟩ =>
    Defined p m v a ∧ Data.inRange .U8 (@mean m p v a).num = true
  | ⟨.If c a b,_,_⟩ =>
    Defined p m v c ∧ ((@mean m p v c).yes → Defined p m v a) ∧
      (¬(@mean m p v c).yes → Defined p m v b)
  | ⟨.SeqIndex a b,_,_⟩ =>
    Defined p m v a ∧ Defined p m v b ∧ HasIndex (@mean m p v a) (@mean m p v b).num
  | ⟨.SeqUpdate a b x,_,_⟩ =>
    Defined p m v a ∧ Defined p m v b ∧ Defined p m v x ∧
      HasIndex (@mean m p v a) (@mean m p v b).num
  | ⟨.SeqSubrange a b x,_,_⟩ =>
    Defined p m v a ∧ Defined p m v b ∧ Defined p m v x ∧
      HasRange (@mean m p v a) (@mean m p v b).num (@mean m p v x).num
  | ⟨.Call i args,_,_⟩ => Args p m v args ∧ Permit p i (@means m p v args)
  | ⟨.Forall bs body,_,_⟩ => Ranges p m v bs (fun w => Defined p m w body)
  | _ => False
noncomputable def Args (p : Schema.Program) (m : Meaning) (v : View) : List Spec → Prop
  | [] => True
  | a :: xs => Defined p m v a ∧ Args p m v xs
noncomputable def Ranges (p : Schema.Program) (m : Meaning) (v : View) (bs : List Binder)
    (body : View → Prop) : Prop :=
  match bs with
  | [] => body v
  | ⟨i,_,.MathInt,some (lo,hi)⟩ :: rest =>
    Defined p m v lo ∧ Defined p m v hi ∧
      ∀ n : Int, (@mean m p v lo).num ≤ n → n < (@mean m p v hi).num →
        Ranges p m (v.bind i (.int n)) rest body
  | _ => False
end

theorem child {ty : Schema.Ty} {sp : Span}
    (ok : Defined p m v ⟨.SeqIndex a b,ty,sp⟩) :
    Specifications.Bounds.Selected p m v a b ty sp := by
  rw [Defined] at ok
  exact Specifications.Bounds.selected ok.2.2.1 ok.2.2.2

theorem divisor {ty : Schema.Ty} {sp : Span}
    (ok : Defined p m v ⟨.Binary .Div a b,ty,sp⟩) : (@mean m p v b).num ≠ 0 := by
  rw [Defined] at ok
  exact ok.2.2 (.inl rfl)

#print axioms child
#print axioms divisor
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands


/-! Basic arithmetic and the two bounded indexes of the search
    predicate. Division by a literal still needs a nonzero divisor. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

def literal : Spec → Bool
  | ⟨.Int s,_,_⟩ => s.toInt?.any fun n => decide (n ≠ 0)
  | _ => false

def basic : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.SeqEmpty,_,_⟩ => true
  | ⟨.Int s,_,_⟩ => s.toInt?.isSome
  | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.SeqLen a,_,_⟩ => basic a
  | ⟨.Binary op a b,_,_⟩ =>
    basic a && basic b && (decide (op ≠ .Div ∧ op ≠ .Mod) || literal b)
  | ⟨.SeqPush a b,_,_⟩ | ⟨.Machine .AddWrap .U8 [a,b],_,_⟩
  | ⟨.Machine .BitXor .U32 [a,b],_,_⟩ => basic a && basic b
  | ⟨.If c a b,_,_⟩ => basic c && basic a && basic b
  | _ => false

theorem fixed (ok : literal e = true) : (@mean m p v e).num ≠ 0 := by
  unfold literal at ok
  split at ok <;> try contradiction
  obtain ⟨_,read,nz⟩ := (Option.any_eq_true ..).mp ok
  rw [mean,read,Option.getD_some,Image.numInt]
  exact of_decide_eq_true nz

theorem simple (ok : basic e = true) : Defined p m v e := by
  induction e using basic.induct <;> simp only [basic,Bool.and_eq_true] at ok <;>
    first | contradiction | skip
  all_goals rw [Defined]
  all_goals first
    | trivial
    | exact ok
    | (rename_i ih; exact ih ok)
    | (rename_i left right; exact ⟨left ok.1,right ok.2⟩)
    | (rename_i test left right; exact ⟨test ok.1.1,fun _ => left ok.1.2,fun _ => right ok.2⟩)
    | skip
  rename_i left right
  refine ⟨left ok.1.1,right ok.1.2,fun op => ?_⟩
  rcases Bool.or_eq_true_iff.mp ok.2 with safe|constant
  · obtain ⟨noDiv,noMod⟩ := of_decide_eq_true safe
    exact False.elim (op.elim noDiv noMod)
  exact fixed constant

theorem sorted (ok : Search.sortedBody e = true) : Defined p m v e := by
  unfold Search.sortedBody at ok
  split at ok <;> try contradiction
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  simp [Defined,Ranges,mean,View.bind,HasIndex,zero]
  intros
  omega

#print axioms simple
#print axioms sorted
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
