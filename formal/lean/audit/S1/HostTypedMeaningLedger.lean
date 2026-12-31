import HostTypedMeaningRange

/-! Ledger's published definition tests all word bounds at each call,
    and returns zero when the domain check fails. Its descending prefix
    keeps this test true for every recursive call from a valid list. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def ledger (p : Program) : Bool :=
  SumLaw.recognized p &&
    match p.specFns with
    | [f] =>
      match f.locals,f.decreases with
      | [⟨_,.Seq (.Int .U64),false,false,_⟩],
        [⟨.SeqLen ⟨.Local 0,.Seq (.Int .U64),_⟩,.MathInt,_⟩] =>
          f.recursive && f.requires.isEmpty
      | _,_ => false
    | _ => false

open Classical in
noncomputable def guardedSum (xs : List Int) : Int :=
  if WordsOK xs then
    if _size : Makoto.Seq.len xs = 0 then 0
    else guardedSum (prior xs) + Makoto.Seq.get xs (Makoto.Seq.len xs - 1)
  else 0
termination_by (Makoto.Seq.len xs + 1).toNat
decreasing_by
  simp only [Makoto.Seq.len,priorSize] at *
  omega

variable {p : Program} [m : Meaning]

theorem sumBody (ok : ledger p = true) (law : Follows p m) (xs : List Int) :
    Meaning.value 0 [row xs] =
      if Makoto.Seq.len xs = 0 then .int 0 else
        .int ((Meaning.value 0 [row (prior xs)]).num +
          Makoto.Seq.get xs (Makoto.Seq.len xs - 1)) := by
  have table := (Bool.and_eq_true_iff.mp ok).1
  unfold SumLaw.recognized at table
  split at table <;> try contradiction
  rename_i f single
  obtain ⟨params,shape⟩ := Bool.and_eq_true_iff.mp table
  have fp := (of_decide_eq_true params).1
  have localVal : (View.given f [row xs]).cur 0 = row xs := by simp [View.given,fp]
  rw [(law 0 f _ (by simp [single])).1]
  generalize f.body = e at shape ⊢
  conv at shape => lhs; whnf
  split at shape <;> try contradiction
  have math : isBool p .MathInt = false := rfl
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  simp only [mean,means,meanBinary,localVal,math,zero,one,Option.getD_some,intOp,numeric,
    Image.numInt,Bool.false_eq_true,if_false,judgedYes]
  have length : (row xs).children.length = xs.length := by simp [row]
  have prefixRow : Image.node .list (slice (row xs).children 0 (Makoto.Seq.len xs - 1)) =
      row (prior xs) := by
    simp [row,prior,slice,Makoto.Seq.subrange,List.map_take]
  have read : nth (Goal.default p (.Int .U64)) (row xs).children (Makoto.Seq.len xs - 1) =
      .int (Makoto.Seq.get xs (Makoto.Seq.len xs - 1)) := readRow _ _
  change either (Image.int ((row xs).children.length : Int) = .int 0) (.int 0)
     (.int ((Meaning.value 0 [.node .list (slice (row xs).children 0
       (((row xs).children.length : Int) - 1))]).num +
      (nth (Goal.default p (.Int .U64)) (row xs).children
       (((row xs).children.length : Int) - 1)).num)) = _
  rw [length]
  change either (Image.int (Makoto.Seq.len xs) = .int 0) (.int 0)
     (.int ((Meaning.value 0 [.node .list (slice (row xs).children 0
       (Makoto.Seq.len xs - 1))]).num +
      (nth (Goal.default p (.Int .U64)) (row xs).children (Makoto.Seq.len xs - 1)).num)) = _
  rw [prefixRow,read,Image.numInt]
  simp [Image.int,either]

theorem sumValue (ok : ledger p = true) (law : Follows p m)
    (xs : List Int) (valid : WordsOK xs) :
    Meaning.value 0 [row xs] = .int (guardedSum xs) := by
  rw [sumBody ok law,guardedSum,if_pos valid]
  by_cases empty : Makoto.Seq.len xs = 0
  · rw [if_pos empty,dif_pos empty]
  rw [if_neg empty,dif_neg empty,sumValue ok law _ (withinPrior valid),Image.numInt]
termination_by xs.length
decreasing_by
  simp only [Makoto.Seq.len,priorSize] at *
  omega

omit m in
theorem outsideSum (xs : List Int) (bad : ¬ WordsOK xs) : guardedSum xs = 0 := by
  rw [guardedSum,if_neg bad]

#print axioms sumBody
#print axioms sumValue
#print axioms outsideSum
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
