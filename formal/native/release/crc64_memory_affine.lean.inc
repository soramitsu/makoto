import Makoto.Crc64Fold
namespace CrcAffine
set_option linter.unusedSimpArgs false
open Makoto.Crc64 Makoto.Crc64Fold
abbrev Byte := BitVec 8

def dot (x : Word) : Nat → List Word → Word
  | _, [] => 0
  | i, c::cs => (if x.getLsbD i then c else 0) ^^^ dot x (i+1) cs

def sums : List Word → List (List Word) → Word
  | x::xs, cs::rest => dot x 0 cs ^^^ sums xs rest
  | _, _ => 0

structure Forms where
  offset : Word
  rows : List (List Word)
  deriving DecidableEq, Inhabited

def Forms.eval (f : Forms) (values : List Word) := f.offset ^^^ sums values f.rows

def basis (n : Nat) : List Word := (List.range n).map (BitVec.twoPow 64)

def next (x : Word) := advance 8 x

private theorem nextZero : next 0 = 0 := by decide +kernel
private theorem nextXor (x y) : next (x ^^^ y) = next x ^^^ next y := advance_xor 8 x y

private theorem dotNext (x i cs) : dot x i (cs.map next) = next (dot x i cs) := by
  induction cs generalizing i with
  | nil => exact nextZero.symm
  | cons c cs ih =>
    simp only [List.map_cons,dot,nextXor,ih]
    split <;> simp only [nextZero, BitVec.zero_xor]

private theorem sumNext (xs rows) : sums xs (rows.map (List.map next)) = next (sums xs rows) := by
  induction xs generalizing rows with
  | nil => exact nextZero.symm
  | cons x xs ih =>
    cases rows with
    | nil => exact nextZero.symm
    | cons c cs => simp [sums,dotNext,ih,nextXor]

private theorem dotRange (x : Word) (base n j : Nat) (wj : j < 64) :
    (dot x base ((List.range' base n).map (BitVec.twoPow 64))).getLsbD j =
      (decide (base ≤ j ∧ j < base+n) && x.getLsbD j) := by
  induction n generalizing base with
  | zero => simp [dot]; omega
  | succ n ih =>
    simp only [List.range'_succ,List.map_cons,dot,BitVec.getLsbD_xor,ih]
    by_cases eq : base = j
    · subst base
      cases h : x.getLsbD j <;> simp [h,BitVec.getLsbD_twoPow,wj]
    · have same : (base ≤ j ∧ j < base + (n+1)) ↔ (base+1 ≤ j ∧ j < base+1+n) := by omega
      cases h : x.getLsbD base <;> simp [h,BitVec.getLsbD_twoPow,eq,Ne.symm eq,same,wj]

private theorem wordBasis (x : Word) : dot x 0 (basis 64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [basis,List.range_eq_range',dotRange x 0 64 i hi]
  simp [hi]

private theorem byteBasis (x : Byte) : dot (x.setWidth 64) 0 (basis 8) = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [basis,List.range_eq_range',dotRange _ _ _ _ hi]
  by_cases small : i < 8
  · simp [small]
  · have zero : x.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [small,zero,hi]

def start (variableSeed : Bool) : Forms :=
  if variableSeed then ⟨0,[basis 64]⟩ else ⟨~~~(0 : Word),[]⟩

def push (f : Forms) : Forms := ⟨next f.offset, (basis 8).map next :: f.rows.map (List.map next)⟩

def invert (f : Forms) : Forms := ⟨~~~f.offset, f.rows⟩

def repeatPush : Nat → Forms → Forms
  | 0,f => f
  | n+1,f => repeatPush n (push f)

def packet (varSeed flip : Bool) (size : Nat) : Forms :=
  let f := repeatPush size (start varSeed)
  if flip then invert f else f

private theorem pushEval (f : Forms) (x : Byte) (values : List Word) :
    (push f).eval (x.setWidth 64 :: values) = byteUpdate (f.eval values) x := by
  simp only [Forms.eval,push,sums,dotNext,byteBasis,sumNext,byteUpdate,← nextXor]
  apply congrArg next
  ac_rfl

private theorem invertEval (f : Forms) (vs : List Word) : (invert f).eval vs = ~~~(f.eval vs) := by
  simp only [invert,Forms.eval]
  exact BitVec.not_xor_left.symm

theorem correct (varSeed flip : Bool) (seed : Word) (xs : List Byte) :
    (packet varSeed flip xs.length).eval (xs.reverse.map (·.setWidth 64) ++ (if varSeed then [seed] else [])) =
      let s := xs.foldl byteUpdate (if varSeed then seed else ~~~(0 : Word))
      if flip then ~~~s else s := by
  have scan (bs : List Byte) (f : Forms) (vs : List Word) :
      (repeatPush bs.length f).eval (bs.reverse.map (·.setWidth 64) ++ vs) =
        bs.foldl byteUpdate (f.eval vs) := by
    induction bs generalizing vs f with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.length_cons, repeatPush, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc,List.singleton_append,List.foldl_cons]
      rw [ih,pushEval]
  have first : (start varSeed).eval (if varSeed then [seed] else []) = (if varSeed then seed else ~~~0) := by
    cases varSeed <;> simp [start,Forms.eval,sums,wordBasis,Word]
  cases flip <;> simp only [packet,Bool.false_eq_true,if_false,if_true,invertEval,scan,first]
#print axioms correct
end CrcAffine
