import DataGoalMeaning
import DataLemmaDigitsMath

/-! Match the three defining expressions on which the payload writer's
    lemma calls depend. Function numbers refer to the linked Core package. -/
namespace Makoto.S1.Raw.Full.Goal.DigitLaw
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def capBody : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      ⟨.Int "1",.MathInt,_⟩
      ⟨.Binary .Mul ⟨.Local 0,.MathInt,_⟩
        ⟨.Call 69 [⟨.Local 0,.MathInt,_⟩,
          ⟨.Binary .Sub ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩],.MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩ => true
  | _ => false

private def digitBody : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      ⟨.Bool true,.Bool,_⟩
      ⟨.Binary .And
        ⟨.Binary .Eq
          ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩ ⟨.Local 1,.MathInt,_⟩,.Int .U8,_⟩,.MathInt,_⟩
          ⟨.Binary .Add ⟨.Local 4,.MathInt,_⟩
            ⟨.Binary .Mod ⟨.Local 5,.MathInt,_⟩ ⟨.Local 3,.MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩,.Bool,_⟩
        ⟨.Call 70 [⟨.Local 0,.Seq (.Int .U8),_⟩,
          ⟨.Binary .Add ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,
          ⟨.Binary .Sub ⟨.Local 2,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,
          ⟨.Local 3,.MathInt,_⟩,⟨.Local 4,.MathInt,_⟩,
          ⟨.Binary .Div ⟨.Local 5,.MathInt,_⟩ ⟨.Local 3,.MathInt,_⟩,.MathInt,_⟩],.Bool,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private def leBody : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      ⟨.Int "0",.MathInt,_⟩
      ⟨.Binary .Add
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩ ⟨.Local 1,.MathInt,_⟩,.Int .U8,_⟩,.MathInt,_⟩
        ⟨.Binary .Mul ⟨.Int "256",.MathInt,_⟩
          ⟨.Call 71 [⟨.Local 0,.Seq (.Int .U8),_⟩,
            ⟨.Binary .Add ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,
            ⟨.Binary .Sub ⟨.Local 2,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩],.MathInt,_⟩,
          .MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩ => true
  | _ => false

private def matchesAt (p : Program) (i : Nat) (params : List Nat) (body : Spec → Bool) : Bool :=
  (p.specFns[i]?).any fun f => decide (f.params = params) && body f.body

def recognized (p : Program) : Bool :=
  matchesAt p 69 [0,1] capBody && matchesAt p 70 [0,1,2,3,4,5] digitBody && matchesAt p 71 [0,1,2] leBody

/-- The interpretation needed by the three calls, restricted to nonnegative
    widths. No assumptions about byte contents or index validity. -/
structure Laws (m : Meaning) : Prop where
  cap : ∀ (r : Int) (n : Nat), @Meaning.value m 69 [.int r,.int n] = .int (r^n)
  dig : ∀ (s : Image) (a r marker v : Int) (n : Nat),
    @Meaning.truth m 70 [s,.int a,.int n,.int r,.int marker,.int v] ↔ digits s r marker n a v
  le : ∀ (s : Image) (a : Int) (n : Nat),
    @Meaning.value m 71 [s,.int a,.int n] = .int (little s n a)

variable {p : Program}

private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem radix : "256".toInt? = some 256 := Int.toInt?_repr 256
private theorem number : isBool p .MathInt = false := rfl
private theorem boolean : isBool p .Bool = true := rfl

variable [m : Meaning]

private theorem capEq {f : SpecFn} (fp : f.params = [0,1]) (shape : capBody f.body = true)
    (r : Int) (n : Nat) :
    mean p (.given f [.int r,.int n]) f.body =
      if n = 0 then .int 1 else .int (r * (Meaning.value 69 [.int r,.int ((n:Int)-1)]).num) := by
  generalize src : f.body = e at shape ⊢
  unfold capBody at shape
  split at shape <;> try contradiction
  simp only [mean,means,meanBinary,number,zero,one,Option.getD_some,intOp,numeric,
    Bool.false_eq_true,if_false,judgedYes,View.given,fp]
  have test : Image.int (n : Int) = Image.int 0 ↔ n = 0 := by simp [Image.int]
  change either (Image.int (n : Int) = .int 0) _ _ = _
  rw [propext test]
  unfold either
  split <;> rfl

private theorem digEq {f : SpecFn} (fp : f.params = [0,1,2,3,4,5]) (shape : digitBody f.body = true)
    (s : Image) (a r marker v : Int) (n : Nat) :
    (mean p (.given f [s,.int a,.int n,.int r,.int marker,.int v]) f.body).yes ↔
      if n = 0 then True else byte s a = .int (marker + v % r) ∧
        Meaning.truth 70 [s,.int (a+1),.int ((n:Int)-1),.int r,.int marker,.int (v/r)] := by
  generalize src : f.body = e at shape ⊢
  unfold digitBody at shape
  split at shape <;> try contradiction
  simp only [mean,means,meanBinary,number,boolean,zero,one,Option.getD_some,intOp,numeric,
    Bool.false_eq_true,if_false,if_true,judgedYes,View.given,fp]
  have test : Image.int (n : Int) = Image.int 0 ↔ n = 0 := by simp [Image.int]
  change (either (Image.int (n : Int) = .int 0) _ _).yes ↔ _
  rw [propext test]
  unfold either
  split
  · exact iff_true_intro rfl
  · rw [judgedYes]
    rfl

private theorem leEq {f : SpecFn} (fp : f.params = [0,1,2]) (shape : leBody f.body = true)
    (s : Image) (a : Int) (n : Nat) :
    mean p (.given f [s,.int a,.int n]) f.body =
      if n = 0 then .int 0 else .int ((byte s a).num +
        256 * (Meaning.value 71 [s,.int (a+1),.int ((n:Int)-1)]).num) := by
  generalize src : f.body = e at shape ⊢
  unfold leBody at shape
  split at shape <;> try contradiction
  simp only [mean,means,meanBinary,number,zero,one,radix,Option.getD_some,intOp,numeric,
    Bool.false_eq_true,if_false,judgedYes,View.given,fp]
  have test : Image.int (n : Int) = Image.int 0 ↔ n = 0 := by simp [Image.int]
  change either (Image.int (n : Int) = .int 0) _ _ = _
  rw [propext test]
  unfold either
  split <;> rfl

theorem ofFollows (eqs : Follows p m) (ok : recognized p = true) : Laws m := by
  simp only [recognized,matchesAt,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨f,atf,fp,fc⟩,⟨g,atg,gp,gc⟩⟩,⟨h,ath,hp,hc⟩⟩ := ok
  constructor
  · intro r n
    induction n with
    | zero => rw [(eqs _ _ _ atf).1,capEq fp fc r 0]; simp
    | succ n ih =>
      rw [(eqs _ _ _ atf).1,capEq fp fc r (n+1),if_neg (Nat.succ_ne_zero _)]
      simp [ih,Int.pow_succ']
  · intro s a r marker v n
    induction n generalizing a v with
    | zero => rw [(eqs _ _ _ atg).2,digEq gp gc s a r marker v 0]; simp [digits]
    | succ n ih =>
      rw [(eqs _ _ _ atg).2,digEq gp gc s a r marker v (n+1),if_neg (Nat.succ_ne_zero _)]
      simp [ih,digits]
  · intro s a n
    induction n generalizing a with
    | zero => rw [(eqs _ _ _ ath).1,leEq hp hc s a 0]; simp [little]
    | succ n ih =>
      rw [(eqs _ _ _ ath).1,leEq hp hc s a (n+1),if_neg (Nat.succ_ne_zero _)]
      simp [ih,little]

#print axioms ofFollows
end Makoto.S1.Raw.Full.Goal.DigitLaw
