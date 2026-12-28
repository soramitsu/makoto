import DataLemmaSum

/-! Recover the numerical value of the recursive specification,
    including the zero case. This is separate from checking the
    generated applications of sum_update in DataLemmaSum. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


private def body : Schema.Spec → Bool
  | ⟨.If
      ⟨.Binary .Eq ⟨.SeqLen ⟨.Local 0,_,_⟩,.MathInt,_⟩ ⟨.Int "0",_,_⟩,_,_⟩
      ⟨.Int "0",_,_⟩
      ⟨.Binary .Add
        ⟨.Call 0 [⟨.SeqSubrange
          ⟨.Local 0,_,_⟩ ⟨.Int "0",_,_⟩
          ⟨.Binary .Sub ⟨.SeqLen ⟨.Local 0,_,_⟩,.MathInt,_⟩ ⟨.Int "1",_,_⟩,_,_⟩,_,_⟩],.MathInt,_⟩
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,_,_⟩
          ⟨.Binary .Sub ⟨.SeqLen ⟨.Local 0,_,_⟩,.MathInt,_⟩
            ⟨.Int "1",_,_⟩,_,_⟩,.Int .U64,_⟩,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def recognized (p : Schema.Program) : Bool :=
  SumLaw.recognized p && (p.specFns[0]?).any fun f => decide (f.params = [0]) && body f.body

theorem replaceTotal {xs : List Image} {i : Nat} (v d : Image) (hi : i < xs.length) :
    ((xs.set i v).map Image.num).sum =
    (xs.map Image.num).sum - ((xs[i]?).getD d).num + v.num := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have one := ih (i := i) (by simpa using hi)
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons,List.getElem?_cons_succ]
      omega

variable {p : Schema.Program} [m : Meaning]

private theorem expand (eqs : Follows p m) (ok : recognized p = true) (s : Image) :
    Meaning.value 0 [s] =
      if s.children.length = 0 then .int 0 else .int
        ((Meaning.value 0 [.node .list (s.children.take (s.children.length - 1))]).num +
        ((s.children[s.children.length - 1]?).getD (.int 0)).num) := by
  simp only [recognized,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,f,fn,params,defn⟩ := ok
  unfold body at defn
  split at defn <;> try contradiction
  rename_i actual
  have mth : isBool p .MathInt = false := rfl
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  rw [(eqs 0 f [s] fn).1,actual]
  simp only [mean,means,meanBinary,View.given,params,mth,zero,one,Option.getD_some,intOp,
    numeric,Image.numInt,Bool.false_eq_true,if_false,judgedYes]
  change either (Image.int ((s.children.length : Int)) = .int 0) (.int 0)
    (.int ((Meaning.value 0 [.node .list (slice s.children 0 (s.children.length - 1))]).num +
      (nth (.int 0) s.children (s.children.length - 1)).num)) = _
  have test : Image.int (s.children.length : Int) = .int 0 ↔ s.children.length = 0 := by
    simp [Image.int]
  rw [propext test]
  unfold either
  split
  · rfl
  · have positive : (1 : Int) ≤ s.children.length := by omega
    have small : (s.children.length - 1 : Int).toNat = s.children.length - 1 := by omega
    simp [slice,nth,positive,small]

theorem sumAt (eqs : Follows p m) (ok : recognized p = true) (s : Image) :
    Meaning.value 0 [s] = .int (s.children.map Image.num).sum := by
  rw [expand eqs ok]
  split
  · rename_i empty
    simp [List.length_eq_zero_iff.mp empty]
  · have recValue := sumAt eqs ok (.node .list (s.children.take (s.children.length - 1)))
    have hi : s.children.length - 1 < s.children.length := by omega
    have decomp := List.take_succ_eq_append_getElem hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s.children.length),List.take_length] at decomp
    rw [recValue,Image.childrenNode,Image.numInt,List.getElem?_eq_getElem hi,Option.getD_some]
    conv => rhs; rw [decomp]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Int.add_zero]
termination_by s.children.length
decreasing_by simp only [Image.childrenNode,List.length_take]; omega

theorem sumValue (eqs : Follows p m) (ok : recognized p = true) (xs : List Image) :
    Meaning.value 0 [.node .list xs] = .int (xs.map Image.num).sum :=
  sumAt eqs ok _

#print axioms sumAt
end Makoto.S1.HostReserve.VC.Package.Ledger
