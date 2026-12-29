import DataErasedVarintPublic

/-! Interpret the recognized formulas on an arbitrary call result. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

abbrev made (s : Store) := (image (slot s 0)).children
abbrev cursor (s : Store) := image (slot s 2)

def Encoded (args : List Value) (s : Store) (out : Value) : Prop :=
  let a := (inputs args 1).num
  let b := (image out).num
  image out = .int (a + width (inputs args 2).num) ∧ a < b ∧
    Shape (made s) a b ∧ Minimal (made s) a b ∧ Image.int (eval (made s) a b 0) = inputs args 2 ∧
    Wrote (inputs args 0).children (made s) a b

def Decoded (p : Program) (args : List Value) (s : Store) (out : Value) : Prop :=
  let a := inputs args 2
  let b := cursor s
  let e := (inputs args 1).num
  let buf := (inputs args 0).children
  let good := (image out).tag = 0
  (good ↔ Ok buf a e (inputs args 3)) ∧
    (good → ((a.num < b.num ∧ b.num ≤ e) ∧ b.num - a.num ≤ 10)) ∧
    (good → b = .int ((stop buf a e (a.num+10)).num+1)) ∧
    (good → inside p (.Enum 3) 0 0 (image out) = .int (eval buf a.num b.num 0)) ∧
    ((image out).tag = 1 → b = a)

def params := [Param.mk 0 .Ref,⟨1,.Value⟩,⟨2,.RefMut⟩,⟨3,.Value⟩]

variable {p : Program} {f : Func} {args : List Value} {s : Store} {out : Value}

theorem paramsOf {ps : List Param} (ok : modes ps = true) : ps = params := by
  unfold modes at ok
  split at ok
  · rfl
  · contradiction

theorem written (ok : writer p f = true) :
    Promises p f args s out ↔ Encoded args s out := by
  simp only [writer,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_⟩,_⟩,ok⟩ := ok
  have decl := exactParams decl
  unfold Promises Post
  rw [matched ok]
  simp [encoding,Little.add,x,valSize,valRead,holdsShape,holdsMinimal,
    numeric,holdsWrote,assign,finals,exclusive,decl,Little.params,Encoded,made]

private theorem allowed {ρ : Valuation} {a b c d : Term} :
    (call 5 a b c d).holds p ρ ↔
      Ok (a.val p ρ).children (b.val p ρ) (c.val p ρ).num (d.val p ρ) := judgedYes

theorem readBack (ok : reader p f = true) :
    Promises p f args s out ↔ Decoded p args s out := by
  simp only [reader,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_⟩,_⟩,ok⟩ := ok
  have decl := paramsOf decl
  unfold Promises Post
  rw [matched ok]
  simp only [decoding,List.forall_mem_cons,List.not_mem_nil,false_implies,
    Term.imp,Term.holdsImp,Term.holdsAnd,Term.holdsLt,Term.holdsLe,Term.holdsEq,
    success,Fold.unwrap,Fold.tag,Term.valIte,payload,Term.valPayload,Term.valTag,allowed,
    Scan.sub,plus,Little.add,valRead,valStop,Term.valBin,Term.valInt,Image.numInt,numeric]
  simp [x,assign,finals,exclusive,decl,params,Decoded,cursor,inside,Image.int]
  grind only

#print axioms written
#print axioms readBack
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
