import EchoFrameInput

/-! Read the six released contract clauses, retaining their expression
    types and binder ranges. Source spans do not affect evaluation. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameInput
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Framed (xs : List Int) (limit : Nat) (n : Int) : Prop :=
  (n = 18446744073709551615 ∨ n ≤ Makoto.Seq.len xs ∧ n ≤ limit) ∧
  (limit = 0 → n = 18446744073709551615) ∧
  (n = 0 → Makoto.Seq.len xs < limit) ∧
  (n = 18446744073709551615 → (limit : Int) ≤ Makoto.Seq.len xs) ∧
  (0 < n ∧ n < 18446744073709551615 → Makoto.Seq.get xs (n-1) = 10) ∧
  ∀ j : Int, 0 ≤ j → j < Makoto.Seq.len xs →
    j < limit ∧ (n = 0 ∨ j+1 < n) → Makoto.Seq.get xs j ≠ 10

variable {p : Program} {f : Func} {xs : List Int} {e : Spec} {v : View} {n : Int} {limit : Nat}

private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem ten : "10".toInt? = some 10 := Int.toInt?_repr 10
private theorem maximum : "18446744073709551615".toInt? = some 18446744073709551615 :=
  Int.toInt?_repr 18446744073709551615

private theorem scalar (p : Program) (i : IntTy) : isBool p (.Int i) = false := rfl

private def bounds : Spec → Bool
  | ⟨.Binary .Or
      ⟨.Binary .Eq
        ⟨.Result,.Int .Usize,_⟩
        ⟨.Int "18446744073709551615",.Int .Usize,_⟩,.Bool,_⟩
      ⟨.Binary .And
        ⟨.Binary .Le
          ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩
          ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩
        ⟨.Binary .Le
          ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩
          ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem boundsYes [Meaning] (ok : bounds e = true)
    (root : v.cur 0 = .node .list (xs.map Image.int))
    (lim : v.cur 1 = .int limit)
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (n = 18446744073709551615 ∨ n ≤ Makoto.Seq.len xs ∧ n ≤ limit) := by
  unfold bounds at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,root,lim,
    compared,intOp,maximum,Makoto.Seq.len]
  simp [Image.yes]

private def zeroLimit : Spec → Bool
  | ⟨.Binary .Implies
      ⟨.Binary .Eq
        ⟨.Local 1,.Int .Usize,_⟩
        ⟨.Int "0",.Int .Usize,_⟩,.Bool,_⟩
      ⟨.Binary .Eq
        ⟨.Result,.Int .Usize,_⟩
        ⟨.Int "18446744073709551615",.Int .Usize,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem zeroLimitYes [Meaning] (ok : zeroLimit e = true)
    (lim : v.cur 1 = .int limit)
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (limit = 0 → n = 18446744073709551615) := by
  unfold zeroLimit at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,lim,zero,
    maximum]
  simp [Image.yes]

private def incomplete : Spec → Bool
  | ⟨.Binary .Implies
      ⟨.Binary .Eq
        ⟨.Result,.Int .Usize,_⟩
        ⟨.Int "0",.Int .Usize,_⟩,.Bool,_⟩
      ⟨.Binary .Lt
        ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩
        ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem incompleteYes [Meaning] (ok : incomplete e = true)
    (root : v.cur 0 = .node .list (xs.map Image.int))
    (lim : v.cur 1 = .int limit)
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (n = 0 → Makoto.Seq.len xs < limit) := by
  unfold incomplete at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,root,lim,
    compared,intOp,zero,Makoto.Seq.len]
  simp [Image.yes]

private def atLimit : Spec → Bool
  | ⟨.Binary .Implies
      ⟨.Binary .Eq
        ⟨.Result,.Int .Usize,_⟩
        ⟨.Int "18446744073709551615",.Int .Usize,_⟩,.Bool,_⟩
      ⟨.Binary .Le
        ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem atLimitYes [Meaning] (ok : atLimit e = true)
    (root : v.cur 0 = .node .list (xs.map Image.int))
    (lim : v.cur 1 = .int limit)
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (n = 18446744073709551615 → (limit : Int) ≤ Makoto.Seq.len xs) := by
  unfold atLimit at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,root,lim,
    compared,intOp,maximum,Makoto.Seq.len]
  simp [Image.yes]

private def endsLF : Spec → Bool
  | ⟨.Binary .Implies
      ⟨.Binary .And
        ⟨.Binary .Lt
          ⟨.Int "0",.MathInt,_⟩
          ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩
        ⟨.Binary .Lt
          ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩
          ⟨.Lift ⟨.Int "18446744073709551615",.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩
      ⟨.Binary .Eq
        ⟨.SeqIndex
          ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩
          ⟨.Binary .Sub
            ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩
            ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,.Int .U8,_⟩
        ⟨.Int "10",.Int .U8,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem endsLFYes [Meaning] (ok : endsLF e = true)
    (root : v.cur 0 = .node .list (xs.map Image.int))
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (0 < n ∧ n < 18446744073709551615 → Makoto.Seq.get xs (n-1) = 10) := by
  unfold endsLF at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,root,compared,
    intOp,numeric,EchoDecimal.get,one,ten,zero,maximum]
  simp [Image.yes]

private def noEarlier : Spec → Bool
  | ⟨.Forall [⟨0,"j",.MathInt,some (⟨.Int "0",.MathInt,_⟩,
      ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩)⟩]
      ⟨.Binary .Implies
        ⟨.Binary .And
          ⟨.Binary .Lt
            ⟨.Bound 0,.MathInt,_⟩
            ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩
          ⟨.Binary .Or
            ⟨.Binary .Eq
              ⟨.Result,.Int .Usize,_⟩
              ⟨.Int "0",.Int .Usize,_⟩,.Bool,_⟩
            ⟨.Binary .Lt
              ⟨.Binary .Add
                ⟨.Bound 0,.MathInt,_⟩
                ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩
              ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩,.Bool,_⟩
        ⟨.Binary .Ne
          ⟨.SeqIndex
            ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩
            ⟨.Bound 0,.MathInt,_⟩,.Int .U8,_⟩
          ⟨.Int "10",.Int .U8,_⟩,.Bool,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private theorem noEarlierYes [Meaning] (ok : noEarlier e = true)
    (root : v.cur 0 = .node .list (xs.map Image.int))
    (lim : v.cur 1 = .int limit)
    (res : v.result = .int n) :
    (mean p v e).yes ↔ (∀ j : Int, 0 ≤ j → j < Makoto.Seq.len xs →
      j < limit ∧ (n = 0 ∨ j+1 < n) → Makoto.Seq.get xs j ≠ 10) := by
  unfold noEarlier at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,judgedYes,scalar,res,root,lim,
    compared,intOp,numeric,EchoDecimal.get,one,ten,View.bind,spread,zero,Makoto.Seq.len]
  simp [Image.yes]

def contract : List Clause → Bool
  | [⟨a,.SpecFile,_⟩,⟨b,.SpecFile,_⟩,⟨c,.SpecFile,_⟩,
     ⟨d,.SpecFile,_⟩,⟨e,.SpecFile,_⟩,⟨h,.SpecFile,_⟩] =>
    bounds a && zeroLimit b && incomplete c && atLimit d && endsLF e && noEarlier h
  | _ => false

theorem promises_iff [Meaning] (ok : check p f = true) (clauses : contract f.ensures = true)
    (t : Store) (xs : List Int) (limit : Nat) (n : Int) :
    Promises p f (args xs limit) t (number n .Usize) ↔ Framed xs limit n := by
  unfold contract at clauses
  split at clauses <;> try contradiction
  rename_i post
  simp only [Bool.and_eq_true] at clauses
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,h⟩ := clauses
  let ini := inputs (args xs limit)
  let w : View := ⟨finals f ini t,ini,image (number n .Usize),fun _ => .unit⟩
  have root : w.cur 0 = .node .list (xs.map Image.int) := by
    simp [w,ini,finals,exclusive,(signature ok).1,inputs,args,EchoParse.imageInput]
  have lim : w.cur 1 = .int limit := by
    simp [w,ini,finals,exclusive,(signature ok).1,inputs,args,number,image,label]
  have res : w.result = .int n := by simp [w,number,image,label]
  change (∀ c ∈ f.ensures, (mean p w c.prop).yes) ↔ _
  rw [post]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    boundsYes (p := p) a root lim res,zeroLimitYes (p := p) b lim res,
    incompleteYes (p := p) c root lim res,atLimitYes (p := p) d root lim res,
    endsLFYes (p := p) e root res,noEarlierYes (p := p) h root lim res,Framed]

#print axioms promises_iff
end Makoto.S1.Raw.Full.Goal.EchoFrameInput
