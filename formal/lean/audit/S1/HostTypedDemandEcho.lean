import HostTypedDemandCore
import EchoDecimal

/-! A decimal step reads the predecessor only after both checks.
    The port predicate reads digits only in its quantified half-open
    interval. Decimal calls have no declared input precondition. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

def quantified : Spec → Bool
  | ⟨.Forall [⟨0,_,.MathInt,some (⟨.Int "0",_,_⟩,⟨.SeqLen ⟨.Local 0,_,_⟩,_,_⟩)⟩]
      ⟨.Binary .And
        ⟨.Binary .Le ⟨.Int "48",_,_⟩
          ⟨.Lift ⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Bound 0,_,_⟩,_,_⟩,_,_⟩,_,_⟩
        ⟨.Binary .Le ⟨.Lift ⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Bound 0,_,_⟩,_,_⟩,_,_⟩
          ⟨.Int "57",_,_⟩,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def port : Spec → Bool
  | ⟨.Binary .And a b,_,_⟩ | ⟨.Binary .Le a b,_,_⟩ => port a && port b
  | ⟨.Call 0 [a,b],_,_⟩ => basic a && basic b
  | a => basic a || quantified a

theorem digit (ok : quantified e = true) : Defined p m v e := by
  unfold quantified at ok
  split at ok <;> try contradiction
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have lo : "48".toInt? = some 48 := Int.toInt?_repr 48
  have hi : "57".toInt? = some 57 := Int.toInt?_repr 57
  simp [Defined,Ranges,mean,View.bind,HasIndex,zero,lo,hi]
  intros
  omega

theorem checkedPort (free : target p 0 .free = true) (ok : port e = true) :
    Defined p m v e := by
  induction e using port.induct <;> simp only [port,Bool.and_eq_true] at ok
  · rename_i left right
    rw [Defined]
    exact ⟨left ok.1,right ok.2,by simp⟩
  · rename_i left right
    rw [Defined]
    exact ⟨left ok.1,right ok.2,by simp⟩
  · rw [Defined,Args,Args,Args]
    exact ⟨⟨simple ok.1,simple ok.2,trivial⟩,openCall free⟩
  exact (Bool.or_eq_true_iff.mp ok).elim simple digit

theorem decimal (free : target p 0 .free = true) (ok : EchoDecimal.body e = true) :
    Defined p m v e := by
  unfold EchoDecimal.body at ok
  split at ok <;> try contradiction
  unfold EchoDecimal.boundedStep at ok
  split at ok <;> try contradiction
  obtain ⟨scale,step⟩ := Bool.and_eq_true_iff.mp ok
  unfold EchoDecimal.scaled at scale
  split at scale <;> try contradiction
  unfold EchoDecimal.digit at step
  split at step <;> try contradiction
  unfold EchoDecimal.predecessor at scale step
  split at scale <;> try contradiction
  split at step <;> try contradiction
  subst_vars
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  have ten : "10".toInt? = some 10 := Int.toInt?_repr 10
  have low : "48".toInt? = some 48 := Int.toInt?_repr 48
  have calls : ∀ args, Permit p 0 args := fun _ => openCall free
  simp [Defined,Args,mean,meanBinary,Image.yes,compared,intOp,numeric,HasIndex,zero,one,ten,low,calls]
  intros
  omega

#print axioms checkedPort
#print axioms decimal
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
