-- Generated from toolchain/nativeproof/np_cert.mkt and its helpers by certificate_writer.sh.
import audit.NativeProof.WriterMachine

namespace NativeProof.CertificateWriterSource
open WriterMachine
set_option linter.unusedVariables false

structure Certificate where
  profile : Bytes
  base : Bytes
  id : Bytes
  goal : Bytes
  translation : Nat
  components : List Nat
  cuts : List Nat
  steps : List Nat
  prepared : Bool
  weights : List Nat
  ends : List Nat

def MAX_BYTES : Nat := 1048576
def DIRECT : Nat := 0
def EXPANDED : Nat := 1
def CONTEXTUAL : Nat := 2
def FOCUSED : Nat := 3
def COMPUTED : Nat := 4
def SPARSE : Nat := 5
def THIN : Nat := 6
def COMPONENTS : Nat := 7
def CASES : Nat := 8
def INDUCTION : Nat := 9
def BOUNDS : Nat := 10
def RECURSIVE : Nat := 11
def RECURSIVE_CORE : Nat := 12
def CONGRUENCE : Nat := 13
def POINTWISE_STORE : Nat := 14
def RELATIONAL : Nat := 15
def POLYNOMIAL : Nat := 16
def ABSTRACT : Nat := 17
def FRAMES : Nat := 18
def READ_CHAIN : Nat := 19
def PACKED_WORD : Nat := 20
def FRAME_OBSERVATIONS : Nat := 21
def GUARDED_CALCULATION : Nat := 22
def REJECTED_CELL : Nat := 23
def CALL_FOOTPRINT : Nat := 24
def CHECKED_CALL_VALUE : Nat := 25
def FRAME_RETURN : Nat := 26
def COPY_STEP : Nat := 27
def PRUNED : Nat := 28
def GROUNDED : Nat := 29
def CONCRETE_ENCODINGS : Nat := 30
def WORD_CASES : Nat := 31
def CASE_COMPONENTS : Nat := 32
def INTEGER_RELATIONS : Nat := 33
def PREDICATE_FACTS : Nat := 34
def FUNCTION_BOUNDS : Nat := 35
def BOUNDED_WORDS : Nat := 36
def TREE : Nat := 37
def SLICED : Nat := 38
def INTEGER_CUTS : Nat := 39
def FOCUSED_CUTS : Nat := 40
def CONTROL : Nat := 41
def FINITE_RANGE : Nat := 42
def INVERTED_CASES : Nat := 43
def CONTRACT_CASES : Nat := 44
def DISCRETE_CASES : Nat := 45
def DISCRETE_RANGES : Nat := 46
def AFFINE : Nat := 47
def ARITHMETIC_CLASSES : Nat := 48
def AFFINE_CLASSES : Nat := 49
def LIFTED_PRODUCTS : Nat := 50
def TRANSLATIONS : Bytes :=
  [100, 105, 114, 101, 99, 116, 32, 101, 120, 112, 97, 110, 100, 101, 100, 32, 99, 111, 110, 116, 101, 120, 116, 117, 97, 108, 32, 102, 111, 99, 117, 115, 101, 100, 32, 99, 111, 109, 112, 117, 116, 101, 100, 32, 115, 112, 97, 114, 115, 101, 32, 116, 104, 105, 110, 32, 99, 111, 109, 112, 111, 110, 101, 110, 116, 115, 32, 99, 97, 115, 101, 115, 32, 105, 110, 100, 117, 99, 116, 105, 111, 110, 32, 98, 111, 117, 110, 100, 115, 32, 114, 101, 99, 117, 114, 115, 105, 118, 101, 32, 114, 101, 99, 117, 114, 115, 105, 118, 101, 95, 99, 111, 114, 101, 32, 99, 111, 110, 103, 114, 117, 101, 110, 99, 101, 32, 112, 111, 105, 110, 116, 119, 105, 115, 101, 95, 115, 116, 111, 114, 101, 32, 114, 101, 108, 97, 116, 105, 111, 110, 97, 108, 32, 112, 111, 108, 121, 110, 111, 109, 105, 97, 108, 32, 97, 98, 115, 116, 114, 97, 99, 116, 32, 102, 114, 97, 109, 101, 115, 32, 114, 101, 97, 100, 95, 99, 104, 97, 105, 110, 32, 112, 97, 99, 107, 101, 100, 95, 119, 111, 114, 100, 32, 102, 114, 97, 109, 101, 95, 111, 98, 115, 101, 114, 118, 97, 116, 105, 111, 110, 115, 32, 103, 117, 97, 114, 100, 101, 100, 95, 99, 97, 108, 99, 117, 108, 97, 116, 105, 111, 110, 32, 114, 101, 106, 101, 99, 116, 101, 100, 95, 99, 101, 108, 108, 32, 99, 97, 108, 108, 95, 102, 111, 111, 116, 112, 114, 105, 110, 116, 32]
def MORE : Bytes :=
  [99, 104, 101, 99, 107, 101, 100, 95, 99, 97, 108, 108, 95, 118, 97, 108, 117, 101, 32, 102, 114, 97, 109, 101, 95, 114, 101, 116, 117, 114, 110, 32, 99, 111, 112, 121, 95, 115, 116, 101, 112, 32, 112, 114, 117, 110, 101, 100, 32, 103, 114, 111, 117, 110, 100, 101, 100, 32, 99, 111, 110, 99, 114, 101, 116, 101, 95, 101, 110, 99, 111, 100, 105, 110, 103, 115, 32, 119, 111, 114, 100, 95, 99, 97, 115, 101, 115, 32, 99, 97, 115, 101, 95, 99, 111, 109, 112, 111, 110, 101, 110, 116, 115, 32, 105, 110, 116, 101, 103, 101, 114, 95, 114, 101, 108, 97, 116, 105, 111, 110, 115, 32, 112, 114, 101, 100, 105, 99, 97, 116, 101, 95, 102, 97, 99, 116, 115, 32, 102, 117, 110, 99, 116, 105, 111, 110, 95, 98, 111, 117, 110, 100, 115, 32, 98, 111, 117, 110, 100, 101, 100, 95, 119, 111, 114, 100, 115, 32, 116, 114, 101, 101, 32, 115, 108, 105, 99, 101, 100, 32, 105, 110, 116, 101, 103, 101, 114, 95, 99, 117, 116, 115, 32, 102, 111, 99, 117, 115, 101, 100, 95, 99, 117, 116, 115, 32, 99, 111, 110, 116, 114, 111, 108, 32, 102, 105, 110, 105, 116, 101, 95, 114, 97, 110, 103, 101, 32, 105, 110, 118, 101, 114, 116, 101, 100, 95, 99, 97, 115, 101, 115, 32, 99, 111, 110, 116, 114, 97, 99, 116, 95, 99, 97, 115, 101, 115, 32, 100, 105, 115, 99, 114, 101, 116, 101, 95, 99, 97, 115, 101, 115, 32, 100, 105, 115, 99, 114, 101, 116, 101, 95, 114, 97, 110, 103, 101, 115, 32, 97, 102, 102, 105, 110, 101, 32, 97, 114, 105, 116, 104, 109, 101, 116, 105, 99, 95, 99, 108, 97, 115, 115, 101, 115, 32, 97, 102, 102, 105, 110, 101, 95, 99, 108, 97, 115, 115, 101, 115, 32, 108, 105, 102, 116, 101, 100, 95, 112, 114, 111, 100, 117, 99, 116, 115, 32]
def FIRST : Nat := 25
def BY : Nat := 0
def GUARDS : Nat := 1
def INTRO : Nat := 2
def SPLIT : Nat := 3
def PREMISE : Nat := 4
def CODEC : Nat := 5
def REFUTE : Nat := 6
def INVERT : Nat := 7
def SPECIALIZE : Nat := 8
def WITNESS_VAR : Nat := 9
def EXISTS_VALUE : Nat := 10
def LEFT : Nat := 11
def RIGHT : Nat := 12
def CONTRACTS : Nat := 13
def CALL : Nat := 14
def CONDITION : Nat := 15
def RECURRENCE : Nat := 16
def RECORDS : Nat := 17
def STEPS : Bytes :=
  [98, 121, 32, 103, 117, 97, 114, 100, 115, 32, 105, 110, 116, 114, 111, 32, 115, 112, 108, 105, 116, 32, 112, 114, 101, 109, 105, 115, 101, 32, 99, 111, 100, 101, 99, 32, 114, 101, 102, 117, 116, 101, 32, 105, 110, 118, 101, 114, 116, 32, 115, 112, 101, 99, 105, 97, 108, 105, 122, 101, 32, 119, 105, 116, 110, 101, 115, 115, 95, 118, 97, 114, 32, 101, 120, 105, 115, 116, 115, 32, 108, 101, 102, 116, 32, 114, 105, 103, 104, 116, 32, 99, 111, 110, 116, 114, 97, 99, 116, 115, 32, 99, 97, 108, 108, 32, 99, 111, 110, 100, 105, 116, 105, 111, 110, 32, 114, 101, 99, 117, 114, 114, 101, 110, 99, 101, 32, 114, 101, 99, 111, 114, 100, 115, 32]
def STEP : Nat := 3
def UNKNOWN : Nat := 18446744073709551615
def D : Bytes :=
  [115, 104, 97, 50, 53, 54, 58, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]

def cat (e : Env) (out' : Bytes) (text' : Bytes) : Option Bytes :=
  (reserve e out' text'.length).bind fun _ =>
  let out' := out' ++ text'
  some out'

def cat_number (e : Env) (out' : Bytes) (n' : Nat) : Option Bytes :=
  let size' := 1
  let top' := 1
  (loop (fun (size', top') =>
      (div n' top').bind fun t1 =>
      some (decide (t1 ≥ 10)))
    (fun (size', top') =>
      (mul top' 10).bind fun top' =>
      (add size' 1).bind fun size' =>
      some (size', top')) e.fuel (size', top')).bind fun (size', top') =>
  (reserve e out' size').bind fun _ =>
  (loop (fun (out', size', top') =>
      some (decide (size' > 0)))
    (fun (out', size', top') =>
      (div n' top').bind fun t2 =>
      (rem t2 10).bind fun t3 =>
      (add 48 t3).bind fun t4 =>
      (toByte t4).bind fun t5 =>
      let out' := out' ++ [byte t5]
      (if decide (top' ≥ 10) then
        (div top' 10).bind fun top' =>
        some top'
      else some top').bind fun top' =>
      (sub size' 1).bind fun size' =>
      some (out', size', top')) e.fuel (out', size', top')).bind fun (out', size', top') =>
  some out'

def push (e : Env) (v' : List Nat) (x' : Nat) : Option (List Nat) :=
  (reserve e v' 1).bind fun _ =>
  let v' := v' ++ [x']
  some v'

def quoted (e : Env) (out' : Bytes) (text' : Bytes) : Option Bytes :=
  (cat e out' [34]).bind fun out' =>
  let from' := 0
  (each text'.length (fun i' (out', from') =>
      (item8 text' i').bind fun t1 =>
      let c' := t1
      if decide (c' ≥ 32) && decide (c' ≠ 34) && decide (c' ≠ 92) then
        some (out', from')
      else
      (slice text' from' i').bind fun t2 =>
      (cat e out' t2).bind fun out' =>
      (add i' 1).bind fun t3 =>
      let from' := t3
      (if decide (c' = 34) then
        (cat e out' [92, 34]).bind fun out' =>
        some out'
      else if decide (c' = 92) then
        (cat e out' [92, 92]).bind fun out' =>
        some out'
      else if decide (c' = 8) then
        (cat e out' [92, 98]).bind fun out' =>
        some out'
      else if decide (c' = 9) then
        (cat e out' [92, 116]).bind fun out' =>
        some out'
      else if decide (c' = 10) then
        (cat e out' [92, 110]).bind fun out' =>
        some out'
      else if decide (c' = 12) then
        (cat e out' [92, 102]).bind fun out' =>
        some out'
      else if decide (c' = 13) then
        (cat e out' [92, 114]).bind fun out' =>
        some out'
      else
        let digits' := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]
        (item8 digits' (c' >>> 4)).bind fun t4 =>
        (item8 digits' (c' &&& 15)).bind fun t5 =>
        let pair' := [byte t4, byte t5]
        (cat e out' [92, 117, 48, 48]).bind fun out' =>
        (cat e out' pair').bind fun out' =>
        some out').bind fun out' =>
      some (out', from')) (out', from')).bind fun (out', from') =>
  (slice text' from' text'.length).bind fun t6 =>
  (cat e out' t6).bind fun out' =>
  (cat e out' [34]).bind fun out' =>
  some out'

def put_word (e : Env) (out' : Bytes) (list' : Bytes) (index' : Nat) : Option Bytes :=
  let left' := index'
  let from' := 0
  after some (scan list'.length (fun i' (out', left', from') =>
      (item8 list' i').bind fun t1 =>
      if decide (t1 ≠ 32) then
        some (.more (out', left', from'))
      else
      if decide (left' = 0) then
        (cat e out' [34]).bind fun out' =>
        (slice list' from' i').bind fun t2 =>
        (cat e out' t2).bind fun out' =>
        (cat e out' [34]).bind fun out' =>
        some (.done out')
      else
      (sub left' 1).bind fun left' =>
      (add i' 1).bind fun t3 =>
      let from' := t3
      some (.more (out', left', from'))) (out', left', from')) fun (out', left', from') =>
  some out'

def put_translation (e : Env) (out' : Bytes) (code' : Nat) : Option Bytes :=
  (if decide (code' < FIRST) then
    (put_word e out' TRANSLATIONS code').bind fun out' =>
    some out'
  else
    (sub code' FIRST).bind fun t1 =>
    (put_word e out' MORE t1).bind fun out' =>
    some out').bind fun out' =>
  some out'

def put_numbers (e : Env) (out' : Bytes) (xs' : List Nat) : Option Bytes :=
  (cat e out' [91]).bind fun out' =>
  (each xs'.length (fun i' out' =>
      (if decide (i' > 0) then
        (cat e out' [44]).bind fun out' =>
        some out'
      else some out').bind fun out' =>
      (item xs' i').bind fun t1 =>
      (cat_number e out' t1).bind fun out' =>
      some out') out').bind fun out' =>
  (cat e out' [93]).bind fun out' =>
  some out'

def put_step (e : Env) (out' : Bytes) (code' : Nat) (a' : Nat) (b' : Nat) : Option Bytes :=
  if decide (code' = BY) || decide (code' = SPLIT) || decide (code' = PREMISE) || decide (code' = SPECIALIZE) || decide (code' = WITNESS_VAR) || decide (code' = EXISTS_VALUE) || decide (code' = CALL) || decide (code' = CONDITION) then
    (cat e out' [123]).bind fun out' =>
    (put_word e out' STEPS code').bind fun out' =>
    (cat e out' [58]).bind fun out' =>
    (if decide (code' = BY) then
      (put_translation e out' a').bind fun out' =>
      some out'
    else if decide (code' = SPECIALIZE) then
      let pair' := [a', b']
      (put_numbers e out' pair').bind fun out' =>
      some out'
    else if decide (code' = EXISTS_VALUE) && decide (a' ≥ 9223372036854775808) then
      (cat e out' [45]).bind fun out' =>
      (cat_number e out' (wrapSub 0 a')).bind fun out' =>
      some out'
    else
      (cat_number e out' a').bind fun out' =>
      some out').bind fun out' =>
    (cat e out' [125]).bind fun out' =>
    some out'
  else
  (put_word e out' STEPS code').bind fun out' =>
  some out'

def encode (e : Env) (c' : Certificate) : Option Bytes :=
  let out' := []
  (cat e out' [123, 34, 98, 97, 115, 101, 34, 58]).bind fun out' =>
  (quoted e out' c'.base).bind fun out' =>
  (if decide (c'.components.length > 0) then
    (cat e out' [44, 34, 99, 111, 109, 112, 111, 110, 101, 110, 116, 115, 34, 58, 91]).bind fun out' =>
    (each c'.components.length (fun i' out' =>
        (if decide (i' > 0) then
          (cat e out' [44]).bind fun out' =>
          some out'
        else some out').bind fun out' =>
        (item c'.components i').bind fun t1 =>
        (put_translation e out' t1).bind fun out' =>
        some out') out').bind fun out' =>
    (cat e out' [93]).bind fun out' =>
    some out'
  else some out').bind fun out' =>
  (if decide (c'.cuts.length > 0) then
    (cat e out' [44, 34, 99, 117, 116, 115, 34, 58]).bind fun out' =>
    (put_numbers e out' c'.cuts).bind fun out' =>
    some out'
  else some out').bind fun out' =>
  (cat e out' [44, 34, 103, 111, 97, 108, 34, 58]).bind fun out' =>
  (quoted e out' c'.goal).bind fun out' =>
  (cat e out' [44, 34, 105, 100, 34, 58]).bind fun out' =>
  (quoted e out' c'.id).bind fun out' =>
  (if c'.prepared then
    (cat e out' [44, 34, 112, 114, 101, 112, 97, 114, 101, 100, 34, 58, 116, 114, 117, 101]).bind fun out' =>
    some out'
  else some out').bind fun out' =>
  (cat e out' [44, 34, 112, 114, 111, 102, 105, 108, 101, 34, 58]).bind fun out' =>
  (quoted e out' c'.profile).bind fun out' =>
  (if decide (c'.steps.length > 0) then
    (cat e out' [44, 34, 115, 116, 101, 112, 115, 34, 58, 91]).bind fun out' =>
    (div c'.steps.length STEP).bind fun t2 =>
    (each t2 (fun i' out' =>
        (if decide (i' > 0) then
          (cat e out' [44]).bind fun out' =>
          some out'
        else some out').bind fun out' =>
        (mul STEP i').bind fun t3 =>
        (item c'.steps t3).bind fun t4 =>
        (mul STEP i').bind fun t5 =>
        (add t5 1).bind fun t6 =>
        (item c'.steps t6).bind fun t7 =>
        (mul STEP i').bind fun t8 =>
        (add t8 2).bind fun t9 =>
        (item c'.steps t9).bind fun t10 =>
        (put_step e out' t4 t7 t10).bind fun out' =>
        some out') out').bind fun out' =>
    (cat e out' [93]).bind fun out' =>
    some out'
  else some out').bind fun out' =>
  (cat e out' [44, 34, 116, 114, 97, 110, 115, 108, 97, 116, 105, 111, 110, 34, 58]).bind fun out' =>
  (put_translation e out' c'.translation).bind fun out' =>
  (cat e out' [44, 34, 119, 101, 105, 103, 104, 116, 115, 34, 58, 91]).bind fun out' =>
  let from' := 0
  (each c'.ends.length (fun i' (out', from') =>
      (if decide (i' > 0) then
        (cat e out' [44]).bind fun out' =>
        some out'
      else some out').bind fun out' =>
      (item c'.ends i').bind fun t11 =>
      let end' := t11
      (slice c'.weights from' end').bind fun t12 =>
      (put_numbers e out' t12).bind fun out' =>
      let from' := end'
      some (out', from')) (out', from')).bind fun (out', from') =>
  (cat e out' [93, 125]).bind fun out' =>
  some out'

end NativeProof.CertificateWriterSource
