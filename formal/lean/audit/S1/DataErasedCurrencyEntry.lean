import DataErasedCurrencyPublic

/-! Public inputs need a positive 128-bit minor-unit count and enough
    space for its canonical spelling. The caller chooses the initial
    bytes, including the suffix that must survive unchanged. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Interleaved
open Little (buffer octet)
open Varint (x)
open Varint.Public (imageBuffer octets bufferFits bufferCleared)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000
attribute [local instance] money

def arguments (m : Int) (xs : List UInt8) := [Full.number m .U128,buffer xs]
def extent (m : Int) := Decimal.width (m/100) + 3

def ValidInput (m : Int) (xs : List UInt8) : Prop :=
  0 < m ∧ m ≤ 340282366920938463463374607431768211455 ∧ xs.length < 2^64 ∧ extent m ≤ xs.length

def Emitted (args : List Value) (s : Store) (out : Value) : Prop :=
  let data := (image (slot s 1)).children
  let n := (image out).num
  let piece := slice data 0 n
  (image out = .int (extent (inputs args 0).num) ∧ n ≤ data.length) ∧
    Canonical piece ∧ Image.int (amount piece) = inputs args 0 ∧ n ≤ 40 ∧
    slice data n data.length = slice (inputs args 1).children n data.length

variable {p : Program} {f : Func} {args : List Value} {s : Store} {out : Value}
    {m : Int} {xs : List UInt8}

theorem numeral (n : Int) (t : IntTy) : image (Full.number n t) = .int n := by
  simp [image,Full.number,label,Image.int]

theorem ready (ok : signature (project p) (Table.layout f) = true)
    (big : wide (project p) = true) (valid : ValidInput m xs) :
    Static.Admissible p f (arguments m xs) ∧
    Requires (project p) (Table.layout f) (arguments m xs) := by
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_,_,word,bs⟩,req⟩,_⟩ := ok
  obtain ⟨pos,fit,small,space⟩ := valid
  have val : Data.inRange .U128 m = true := by
    simp [Data.inRange,Data.bits,Data.signed]
    omega
  change modes f.params = true at decl
  change f.locals[0]?.map LocalDecl.ty = _ at word
  change f.locals[1]?.map LocalDecl.ty = _ at bs
  unfold arguments
  constructor
  · refine ⟨by rw [parameters decl];rfl,?_,?_,?_⟩
    · intro i v l hit at'
      match i with
      | 0 =>
        simp at hit
        rw [at'] at word
        simp [← hit,Option.some.inj word,Full.number,Full.fits,val]
      | 1 =>
        simp at hit
        rw [at'] at bs
        rw [Option.some.inj bs,← hit]
        exact bufferFits small
      | _+2 => simp at hit
    · simp [buffer,octet,Full.number,Value.live,Value.every,filled,List.all_map,List.all_eq_true]
    · simp only [List.flatMap_cons,bufferCleared,List.nil_append]
      simp [Value.owners,Full.number,Kind.owns]
  · refine ⟨?_,(matched req).mpr ?_⟩
    · intro i v l ty hit at' eq
      change f.locals[i]? = some l at at'
      match i with
      | 0 => simp [at',eq] at word
      | 1 =>
        simp at hit
        simp [at',eq] at bs
        subst ty
        simp [← hit,buffer,Value.children,most,big]
        omega
      | _+2 => simp at hit
    · simp [capacity,Formatter.room,Formatter.plus,Formatter.divBy,x,Varint.Public.assign,numeric,
        width,inputs,numeral,imageBuffer,octets]
      exact ⟨pos,.inr space⟩

theorem emitted (ok : signature p f = true) :
    Promises p f args s out ↔ Emitted args s out := by
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_⟩,_⟩,post⟩ := ok
  have exact := parameters decl
  unfold Promises Post
  rw [matched post]
  simp [output,Formatter.limit,Formatter.fields,Formatter.region,Formatter.plus,Formatter.divBy,
    width,result,amountOf,x,numeric,Varint.Public.assign,finals,exclusive,exact,params,Emitted,extent]

#print axioms numeral
#print axioms ready
#print axioms emitted
end Makoto.S1.Raw.Full.Goal.Erased.Currency
