import HostFiniteDerived

/-! Interpret the decoded predicates and mathematical quotient and
    remainder expressions. Negative dividends use the opposite quotient
    at the negated dividend, for either sign of the divisor. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def legal (x y : Int) := y ≠ 0 ∧ ¬(x = -2147483648 ∧ y = -1)

def domain : Schema.Spec → Bool
  | ⟨.Binary .And
     ⟨.Binary .Ne ⟨.Local 1,.Int .I32,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
     ⟨.Not ⟨.Binary .And
       ⟨.Binary .Eq ⟨.Local 0,.Int .I32,_⟩ ⟨.IntMin .I32,_,_⟩,_,_⟩
       ⟨.Binary .Eq ⟨.Local 1,.Int .I32,_⟩ ⟨.Int "-1",_,_⟩,_,_⟩,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def magnitude : Schema.Spec → Bool
  | ⟨.If ⟨.Binary .Lt ⟨.Local 0,_,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
      ⟨.Neg ⟨.Local 0,_,_⟩,_,_⟩ ⟨.Local 0,_,_⟩,_,_⟩ => true
  | _ => false

def quotient : Schema.Spec → Bool
  | ⟨.If ⟨.Binary .Ge ⟨.Lift ⟨.Local 0,_,_⟩,_,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
      ⟨.Binary .Div ⟨.Lift ⟨.Local 0,_,_⟩,_,_⟩ ⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩,_,_⟩
      ⟨.Neg ⟨.Binary .Div ⟨.Neg ⟨.Lift ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩
        ⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def remainder : Schema.Spec → Bool
  | ⟨.Binary .Sub ⟨.Lift ⟨.Local 0,_,_⟩,_,_⟩
      ⟨.Binary .Mul ⟨.Call 2 [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩],.MathInt,_⟩
        ⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def recognized (p : Schema.Program) : Bool :=
  Law.lookup p 0 [0,1] domain && Law.lookup p 1 [0] magnitude &&
  Law.lookup p 2 [0,1] quotient && Law.lookup p 3 [0,1] remainder

structure Equations [Meaning] : Prop where
  defined : ∀ x y : Int, Meaning.truth 0 [.int x,.int y] ↔ legal x y
  abs : ∀ x : Int, Meaning.value 1 [.int x] = .int x.natAbs
  quot : ∀ x y : Int, Meaning.value 2 [.int x,.int y] = .int (x.tdiv y)
  rem : ∀ x y : Int, Meaning.value 3 [.int x,.int y] = .int (x.tmod y)

variable {p : Schema.Program} [m : Meaning]

omit m in
theorem negative {x y : Int} (lt : x < 0) : x.tdiv y = -((-x) / y) := by
  rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x by omega),Int.neg_tdiv,Int.neg_neg]

theorem equations (eqs : Follows p m) (ok : recognized p = true) : Equations := by
  simp only [recognized,Law.lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,fa,pa,da⟩,b,fb,pb,db⟩,c,fc,pc,dc⟩,d,fd,pd,dd⟩ := ok
  have zero : ("0".toInt?).getD 0 = 0 := by cbv
  have one : ("-1".toInt?).getD 0 = -1 := by cbv
  have quo : ∀ x y : Int, Meaning.value 2 [.int x,.int y] = .int (x.tdiv y) := by
    intro x y
    unfold quotient at dc
    split at dc <;> try contradiction
    rename_i body
    rw [(eqs 2 c _ fc).1,body]
    simp only [mean,meanBinary,pc,View.given,zero,judgedYes]
    change either (x ≥ 0) (.int (x / y)) (.int (-((-x) / y))) = _
    unfold either
    split
    · rename_i yes
      rw [Int.tdiv_eq_ediv_of_nonneg yes]
    · rw [negative (by omega : x < 0)]
  refine ⟨?_,?_,quo,?_⟩
  · intro x y
    unfold domain at da
    split at da <;> try contradiction
    rename_i body
    rw [(eqs 0 a _ fa).2,body]
    have flag : isBool p (.Int .I32) = false := rfl
    have bottom : low .I32 = -2147483648 := by decide
    simp only [mean,meanBinary,pa,View.given,zero,one,bottom,judgedYes,flag,Bool.false_eq_true,
      ite_false]
    change (Image.int y ≠ .int 0 ∧ ¬(Image.int x = .int (-2147483648) ∧ Image.int y = .int (-1))) ↔ _
    simp [Image.int,legal]
  · intro x
    unfold magnitude at db
    split at db <;> try contradiction
    rename_i body
    rw [(eqs 1 b _ fb).1,body]
    simp only [mean,meanBinary,pb,View.given,zero,judgedYes]
    change either (x < 0) (.int (-x)) (.int x) = _
    unfold either
    split <;> congr 1 <;> omega
  · intro x y
    unfold remainder at dd
    split at dd <;> try contradiction
    rename_i body
    rw [(eqs 3 d _ fd).1,body]
    have flag : isBool p .MathInt = false := rfl
    simp only [mean,means,meanBinary,pd,View.given,flag,Bool.false_eq_true,ite_false]
    change Image.int (x - (Meaning.value 2 [.int x,.int y]).num * y) = _
    rw [quo,Image.numInt,Int.tmod_def,Int.mul_comm]

#print axioms equations
end Makoto.S1.HostReserve.VC.Package.DivRem
