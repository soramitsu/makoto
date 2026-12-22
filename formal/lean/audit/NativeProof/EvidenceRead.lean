import Lean.Data.Json.Basic
import audit.NativeProof.EvidenceWire

namespace NativeProof.EvidenceRead
open Lean EvidenceReplay EvidenceWire EvidenceSource

private def selectors : List Selector :=
  [.direct, .expanded, .contextual, .focused, .computed, .sparse, .thin, .components,
   .cases, .induction, .bounds, .recursive, .recursiveCore, .congruence, .pointwiseStore,
   .relational, .polynomial, .abstract, .frames, .readChain, .packedWord, .frameObservations,
   .guardedCalculation, .rejectedCell, .callFootprint, .checkedCallValue, .frameReturn,
   .copyStep, .pruned, .grounded, .concreteEncodings, .wordCases, .caseComponents,
   .integerRelations, .predicateFacts, .functionBounds, .boundedWords, .tree, .sliced,
   .integerCuts, .focusedCuts, .control, .finiteRange, .invertedCases, .contractCases,
   .discreteCases, .discreteRanges, .affine, .arithmeticClasses, .affineClasses,
   .liftedProducts]

def selector (name : String) : Option Selector :=
  selectors.find? fun s => selectorName s == name

theorem selector_inverse (s : Selector) : selector (selectorName s) = some s := by
  cases s <;> decide

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexPairs : List Char → Option Bytes
  | [] => some []
  | a :: b :: tail => do
    let high ← hexValue a
    let low ← hexValue b
    return (16*high + low).toUInt8 :: (← hexPairs tail)
  | [_] => none

def digest (value : Json) : Option Bytes := do
  let s ← value.getStr?.toOption
  guard (s.startsWith "sha256:" && s.length == 71)
  hexPairs (s.toList.drop 7)

def readList (f : Json → Option α) (j : Json) : Option (List α) := do
  let items ← j.getArr?.toOption
  items.toList.mapM f

def unsigned (width : Nat) (j : Json) : Option (BitVec width) := do
  let n ← j.getNat?.toOption
  guard (n < 2^width)
  return BitVec.ofNat width n

def step (j : Json) : Option Step := do
  match j with
  | .str name =>
    match name with
    | "guards" => some .guards | "intro" => some .intro | "codec" => some .codec
    | "refute" => some .refute | "invert" => some .invert | "left" => some .left
    | "right" => some .right | "contracts" => some .contracts
    | "recurrence" => some .recurrence | "records" => some .records
    | _ => none
  | .obj m =>
    let [(tag, arg)] := m.toList | none
    match tag with
    | "by" => return .by (← selector (← arg.getStr?.toOption))
    | "split" => return .split (← unsigned 16 arg)
    | "premise" => return .premise (← unsigned 16 arg)
    | "witness_var" => return .witnessVar (← unsigned 16 arg)
    | "call" => return .call (← unsigned 16 arg)
    | "condition" => return .condition (← unsigned 16 arg)
    | "exists" =>
      let z ← arg.getInt?.toOption
      guard (-32768 ≤ z && z < 32768)
      return .exists (BitVec.ofInt 16 z)
    | "specialize" =>
      let [a, b] ← readList (unsigned 16) arg | none
      return .specialize a b
    | _ => none
  | _ => none

def field (j : Json) (name : String) := (j.getObjVal? name).toOption

def optionalList (j : Json) (name : String) (f : Json → Option α) : Option (List α) :=
  match field j name with
  | none => some []
  | some v => readList f v

abbrev Input := List Char
abbrev Parser (α : Type) := Input → Option (α × Input)

def stringBody : Input → List Char → Option (String × Input)
  | [], _ => none
  | '"' :: rest, rev => some (String.ofList rev.reverse, rest)
  | '\\' :: 'u' :: '0' :: '0' :: a :: b :: rest, rev => do
    let n := 16 * (← hexValue a) + (← hexValue b)
    guard (n < 32)
    stringBody rest (Char.ofNat n :: rev)
  | '\\' :: c :: rest, rev => do
    let escaped ← match c with
      | '"' => some '"' | '\\' => some '\\' | 'b' => some (Char.ofNat 8)
      | 't' => some '\t' | 'n' => some '\n' | 'f' => some (Char.ofNat 12)
      | 'r' => some '\r' | _ => none
    stringBody rest (escaped :: rev)
  | c :: rest, rev => do
    guard (c.toNat ≥ 32 && c != '\\')
    stringBody rest (c :: rev)

def stringValue : Parser String
  | '"' :: rest => stringBody rest []
  | _ => none

def integer (negative : Bool) (input : Input) : Option (Json × Input) := do
  let (digits, rest) := input.span Char.isDigit
  guard (!digits.isEmpty && digits.length ≤ 19)
  let n := Nat.ofDigitChars 10 digits 0
  let z : Int := if negative then -(n : Int) else (n : Int)
  return (.num (Lean.JsonNumber.fromInt z), rest)

/-- Each separator consumes input. The explicit counter bounds repetition
even when the element parser is supplied as an argument. -/
def elements (item : Parser α) (close : Char) :
    Nat → Input → List α → Option (List α × Input)
  | 0, _, _ => none
  | n+1, input, rev => do
    let (v, mark :: rest) ← item input | none
    if mark == close then return ((v :: rev).reverse, rest)
    guard (mark == ',')
    elements item close n rest (v :: rev)

def collection (budget : Nat) (item : Parser α) (close : Char) (input : Input) : Option (List α × Input) :=
  match input with
  | [] => none
  | c :: rest => if c == close then some ([], rest)
                 else elements item close budget input []

def memberValue (value : Parser Json) (input : Input) : Option ((String × Json) × Input) := do
  let (k, ':' :: tail) ← stringValue input | none
  let (v, rest) ← value tail
  return ((k,v), rest)

/-- Only the UTF-8 strings, true flag, signed decimal integers, arrays and objects used
by certificates are admitted. Four nested containers suffice for the pair
in a specialization step. -/
def jsonValue (budget : Nat) : Nat → Parser Json
  | depth, input => do
    match input with
    | '"' :: rest =>
      let (s, tail) ← stringBody rest []
      return (.str s, tail)
    | '-' :: rest => integer true rest
    | '[' :: rest =>
      let n+1 := depth | none
      let (xs, tail) ← collection budget (jsonValue budget n) ']' rest
      return (.arr xs.toArray, tail)
    | '{' :: rest =>
      let n+1 := depth | none
      let (xs, tail) ← collection budget (memberValue (jsonValue budget n)) '}' rest
      return (Json.mkObj xs, tail)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => return (.bool true, rest)
    | _ => integer false input

def parse (s : String) : Option Json := do
  let input := s.toList
  let (j, []) ← jsonValue input.length 4 input | none
  return j

def preparedFlag (j : Json) : Bool :=
  match field j "prepared" with
  | some (.bool true) => true
  | _ => false

def readFields (j : Json) : Option Cert := do
  let p ← (← field j "profile").getStr?.toOption
  let b ← digest (← field j "base")
  let i ← (← field j "id").getStr?.toOption
  let g ← digest (← field j "goal")
  let tr ← selector (← (← field j "translation").getStr?.toOption)
  let parts ← optionalList j "components" (fun v => v.getStr?.toOption >>= selector)
  let cuts ← optionalList j "cuts" (unsigned 32)
  let steps ← optionalList j "steps" step
  let weights ← readList (readList (unsigned 64)) (← field j "weights")
  return ⟨⟨p,b,i,g⟩,tr,parts,cuts,steps,weights,preparedFlag j⟩

/-- Reconstruct the typed certificate from the supplied bytes. Comparing
the canonical encoding also rejects duplicate and unknown properties and
alternative spellings in readers that normalize them. -/
def read (bytes : Bytes) : Option Cert := do
  guard (bytes.length ≤ byteLimit)
  let text ← String.fromUTF8? ⟨bytes.toArray⟩
  let j ← parse text
  let c ← readFields j
  guard ((← canonical c) == bytes)
  return c

theorem exact_bytes (bytes : Bytes) (c : Cert) (h : read bytes = some c) :
    canonical c = some bytes := by
  simp only [read, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,_,wire,encoded,_,same,final⟩ := h
  cases final
  simpa [show wire = bytes by simpa [guard] using same] using encoded

/-- A receipt proof using a typed candidate can be reused after checking
that the bytes actually decode to that candidate. -/
theorem replay_eq (c : Cert) (route : Regenerate G) (kernel : Matrix → Weights → Bool)
    (expected : Expected) (goal : G) (bytes : Bytes) (decoded : read bytes = some c) :
    accept read canonical route kernel expected goal bytes =
      accept (fun _ => some c) canonical route kernel expected goal bytes := by
  simp only [accept, decoded]

end NativeProof.EvidenceRead
