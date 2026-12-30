import HostTypedDemandCore
import HostFiniteDivModel

/-! The sum reads and slices only a nonempty input. The signed
    quotient divides by its actual second parameter in both branches,
    and the remainder passes the same parameter to the quotient. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

open HostReserve.VC.Package

def dropLast : Spec → Bool
  | ⟨.Binary .Sub ⟨.SeqLen ⟨.Local 0,_,_⟩,_,_⟩ ⟨.Int "1",_,_⟩,_,_⟩ => true
  | _ => false

def sum : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.SeqLen ⟨.Local 0,_,_⟩,.MathInt,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
      ⟨.Int "0",_,_⟩
      ⟨.Binary .Add
        ⟨.Call 0 [⟨.SeqSubrange ⟨.Local 0,_,_⟩ ⟨.Int "0",_,_⟩ a,_,_⟩],_,_⟩
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,_,_⟩ b,_,_⟩,_,_⟩,_,_⟩,_,_⟩ =>
          dropLast a && dropLast b
  | _ => false

theorem sumStep (free : target p 0 .free = true) (ok : sum e = true) :
    Defined p m v e := by
  unfold sum at ok
  split at ok <;> try contradiction
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
  unfold dropLast at lo hi
  split at lo <;> try contradiction
  split at hi <;> try contradiction
  subst_vars
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  have word : isBool p .MathInt = false := rfl
  have calls : ∀ args, Permit p 0 args := fun _ => openCall free
  rw [Defined]
  refine ⟨by simp [Defined,zero],fun _ => by simp [Defined,zero],fun neq => ?_⟩
  simp only [mean,meanBinary,word,zero,Option.getD_some,Bool.false_eq_true,if_false,judgedYes] at neq
  have len : (v.cur 0).children.length ≠ 0 := by
    intro no
    apply neq
    rw [no]
    rfl
  have range : HasRange (v.cur 0) 0 ((v.cur 0).children.length - 1) := by
    unfold HasRange
    omega
  have point : HasIndex (v.cur 0) ((v.cur 0).children.length - 1) := by
    unfold HasIndex
    omega
  simp [Defined,Args,mean,meanBinary,intOp,numeric,zero,one,calls,range,point]

theorem quotient (params : g.params = [0,1]) (ok : DivRem.quotient e = true)
    (nz : y ≠ 0) : Defined p m (.given g [.int x,.int y]) e := by
  unfold DivRem.quotient at ok
  split at ok <;> try contradiction
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  simp [Defined,mean,zero,View.given,params,List.lookup_cons,nz]

theorem remainder (params : g.params = [0,1]) (ok : DivRem.remainder e = true)
    (called : target p 2 .divisor = true)
    (nz : y ≠ 0) : Defined p m (.given g [.int x,.int y]) e := by
  unfold DivRem.remainder at ok
  split at ok <;> try contradiction
  simp [Defined,Args,mean,means,View.given,params,List.lookup_cons]
  exact allowed called ⟨x,y,nz,rfl⟩

#print axioms sumStep
#print axioms quotient
#print axioms remainder
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands


/-! The total's live branch selects and replaces the same in-bounds
    byte. Prove that the next real argument satisfies the declaration
    after this update and that the checked cast is representable. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

def offset : Spec → Bool
  | ⟨.Machine .AddWrap .U8 [⟨.Machine .Cast .U8 [⟨.Local 1,_,_⟩],_,_⟩,
      ⟨.Int "1",_,_⟩],_,_⟩ => true
  | _ => false

def continuation : Spec → Bool
  | ⟨.Call 1 [⟨.SeqUpdate ⟨.Local 0,_,_⟩ ⟨.Local 1,_,_⟩ x,_,_⟩,
      ⟨.Binary .Sub ⟨.Local 1,_,_⟩ ⟨.Int "1",_,_⟩,_,_⟩],_,_⟩ => offset x
  | _ => false

def visit : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
      ⟨.Machine .AddWrap .U8 [⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Int "0",_,_⟩,_,_⟩,⟨.Int "1",_,_⟩],_,_⟩
      ⟨.Call 0 [⟨.Call 0 [⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Local 1,_,_⟩,_,_⟩,recur],_,_⟩,x],_,_⟩,_,_⟩ =>
      continuation recur && offset x
  | _ => false

theorem locate (valid : Inside xs x) : HasIndex (row xs) x := by
  simpa only [HasIndex,row,Image.childrenNode,List.length_map,Makoto.Seq.len] using valid.2.1

theorem validCast (valid : Inside xs x) : Data.inRange .U8 x = true := by
  obtain ⟨_,⟨lo,_⟩,hi⟩ := valid
  change decide (0 ≤ x ∧ x < 256) = true
  exact decide_eq_true (by omega)

private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1

theorem advance (next : target p 1 .visit = true) (seq : v.cur 0 = row xs)
    (index : v.cur 1 = .int x) (valid : Inside xs x) (nz : x ≠ 0)
    (ok : continuation e = true) : Defined p m v e := by
  unfold continuation at ok
  split at ok <;> try contradiction
  unfold offset at ok
  split at ok <;> try contradiction
  subst_vars
  have bound := locate valid
  have cast := validCast valid
  have add (x y : Int) : wordMean .AddWrap .U8 x y = WorkspaceModel.add8 x y := rfl
  simp [Defined,Args,mean,means,seq,index,one,bound,cast,meanBinary,numeric,intOp,add]
  change Permit p 1 [WorkspaceModel.write8 (row xs) x,.int (x - 1)]
  rw [writeRow]
  exact allowed next ⟨_,_,withinSlot valid nz,rfl⟩

theorem visitingStep (free : target p 0 .free = true) (next : target p 1 .visit = true)
    (params : g.params = [0,1]) (valid : Inside xs x)
    (ok : visit e = true) : Defined p m (.given g [row xs,.int x]) e := by
  unfold visit at ok
  split at ok <;> try contradiction
  obtain ⟨recCall,plus⟩ := Bool.and_eq_true_iff.mp ok
  unfold offset at plus
  split at plus <;> try contradiction
  subst_vars
  let v := View.given g [row xs,.int x]
  have seq : v.cur 0 = row xs := by simp [v,View.given,params,List.lookup_cons]
  have index : v.cur 1 = .int x := by simp [v,View.given,params,List.lookup_cons]
  have add : ∀ ds, Permit p 0 ds := fun _ => openCall free
  have bound := locate valid
  have cast := validCast valid
  have start : HasIndex (row xs) 0 := by unfold HasIndex at *; omega
  have word : isBool p .MathInt = false := rfl
  change Defined p m v _
  simp [Defined,Args,mean,meanBinary,Image.yes,word,zero,one,seq,index,bound,cast,start,add]
  intro nz
  exact advance next seq index valid nz recCall

#print axioms validCast
#print axioms advance
#print axioms visitingStep
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
